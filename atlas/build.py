"""One build for GitHub Pages, a local file tree, and a machine-readable catalogue."""

import json
import re
import subprocess
from collections import defaultdict
from html.parser import HTMLParser
from pathlib import Path
from posixpath import dirname, join, normpath
from urllib.parse import parse_qs, unquote, urlsplit

from .cover_census import csv_data
from .cube import certificates
from .data import HERE, REPO, ROOT
from .echo import beyond, cinema, detective
from .echo import page as clocks
from .lights import page as lights
from .experiments import experiments, lab_page
from .figures import EXAMPLES, graph, miniature, svg
from .history import delta
from .journal import feed, journal, recent, sitemap
from .reader import reader, sources
from .view import LABS, Site, bibtex, embedded


def render(data):
    files = {
        name: (HERE / "static" / name).read_text(encoding="utf8")
        for name in (
            "site.css",
            "site.js",
            "catalogue.js",
            "declarations.js",
            "math.js",
            "clique.js",
            "journal.js",
            "posters.js",
            "covers.js",
            "solid.js",
            "solid-view.js",
            "labs.js",
            "reader.css",
            "paths.js",
            "path-ui.js",
            "reader.js",
            "mark.svg",
        )
    }
    clocks.install(files)
    detective.install(files)
    cinema.install(files)
    beyond.install(files)
    lights.install(files)
    module_count = sources(data, files)
    for family in data["families"]:
        for document in family["documents"]:
            for version in document["versions"]:
                path = version["pdf"]
                files[path] = (ROOT / path).read_bytes()
    files["NOTICE.txt"] = (ROOT / "NOTICE.md").read_bytes()
    files["clock-fold.svg"] = (HERE / "figures/clock-fold.svg").read_bytes()
    files["preview.png"] = (HERE / "figures/preview.png").read_bytes()
    files["vendor/qrcode.js"] = (HERE / "static/vendor/qrcode.js").read_bytes()
    files["formalization.yaml"] = (ROOT / "lean/formalization.yaml").read_bytes()
    for path in (ROOT / "licenses").glob("*.txt"):
        files["licenses/" + path.name] = path.read_bytes()
    files["cube-data.js"] = "globalThis.CubeTable=" + embedded(certificates()) + ";\n"
    parts = json.loads((HERE / "figures/cube-parts.json").read_bytes())
    files["cube-parts.js"] = "globalThis.CubeParts=" + embedded(parts) + ";\n"
    files["cube-0357.stl"] = (HERE / "figures/cube-0357.stl").read_bytes()
    for deck in ("challenges.pdf", "challenges.zh-CN.pdf"):
        files[deck] = (HERE / "figures" / deck).read_bytes()
    files["cube-minima.csv"] = csv_data()
    files["catalog.json"] = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    files["catalog.schema.json"] = (HERE / "catalog.schema.json").read_text(encoding="utf8")
    files["changes.json"] = json.dumps(delta(data), ensure_ascii=False, indent=2) + "\n"
    files["citations.bib"] = (
        "\n\n".join(
            bibtex(doc, v) for f in data["families"] for doc in f["documents"] for v in doc["versions"]
        )
        + "\n"
    )
    for i, (n, steps) in enumerate(EXAMPLES):
        files[f"graph-{i}.svg"] = svg(
            340, 340, graph(i), f"Cayley graph modulo {n} with steps ±" + ", ±".join(map(str, steps))
        )
    for lab in LABS:
        files[f"mini-{lab}.svg"] = miniature(lab)
    rows = recent(data)
    if rows:
        files["updates.atom"] = feed(rows)
    for lang in (False, True):
        site = Site(data, lang)
        files["index" + site.end] = site.catalogue()
        files["updates" + site.end] = journal(site, rows)
        files["reader" + site.end] = reader(site, module_count)
        files["verification" + site.end] = site.verification()
        files["overview" + site.end] = site.overview()
        files["experiments" + site.end] = experiments(site)
        files["echo" + site.end] = clocks.page(site)
        files["detective" + site.end] = detective.page(site)
        files["film" + site.end] = cinema.page(site)
        files["beyond" + site.end] = beyond.page(site)
        files["lights" + site.end] = lights.page(site)
        for f in data["families"]:
            files["r/" + f["id"] + site.end] = site.family(f)
        for lab in LABS:
            files[lab + site.end] = lab_page(site, lab)
    files["sitemap.xml"] = sitemap(files)
    return files


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []

    def handle_starttag(self, tag, attrs):
        for attr, value in attrs:
            if attr == "id":
                if not value or value in self.ids:
                    raise ValueError(f"Invalid or duplicate ID: {value}")
                self.ids.add(value)
            elif attr in ("href", "src"):
                self.links.append(value)
            elif attr == "for" and tag == "label":
                self.links.append("#" + value)


def verify_pins(links):
    """Resolve immutable GitHub links locally in one Git process, including historical PDF blobs."""
    pins = {}
    raw = REPO.replace("github.com", "raw.githubusercontent.com")
    for url in links:
        match = re.fullmatch(
            rf"(?:{re.escape(REPO)}/(blob|tree)|{re.escape(raw)})/"
            r"([0-9a-f]{40})/(.+)",
            url,
        )
        if not match:
            continue
        kind, ref, path = match.groups()
        path = unquote(path)
        if any(c in path for c in ("\n", "\r", "\0")):
            raise ValueError("Unexpected control character in a source URL")
        pins[f"{ref}:{path}"] = kind or "blob"
        if kind != "tree":
            pins[f"HEAD:{path}"] = "blob"
    if not pins:
        return
    results = subprocess.check_output(
        ["git", "cat-file", "--batch-check=%(objectname) %(objecttype)"],
        input="".join(f"{key}\n" for key in pins),
        cwd=ROOT,
        encoding="utf-8",
    ).splitlines()
    objects = dict(zip(pins, results, strict=True))
    for key, kind in pins.items():
        if not objects[key].endswith(" " + kind):
            raise ValueError(f"Unresolved {kind} at {key}")
        if kind == "blob" and objects[key] != objects["HEAD:" + key.split(":", 1)[1]]:
            raise ValueError(f"Pinned source differs from the current Git object at {key}")


def check_pages(files):
    local = defaultdict(set)
    external = set()
    modules = json.loads(files.get("modules.json", '{"modules":[]}'))["modules"]
    locations = {m["path"]: m["lines"] for m in modules}
    local_imports = {m["path"]: [modules[i]["path"] for i in m["imports"]] for m in modules}

    def reaches(start, target):
        stack, seen = [start], {start}
        while stack:
            for dependency in local_imports.get(stack.pop(), []):
                if dependency == target:
                    return True
                if dependency not in seen:
                    seen.add(dependency)
                    stack.append(dependency)
        return False

    total = 0
    pages = {}
    for name, source in files.items():
        if not name.endswith(".html"):
            continue
        page = Links()
        page.feed(source)
        page.close()
        pages[name] = page.ids
        for link in page.links:
            total += 1
            parsed = urlsplit(link)
            if parsed.scheme == "https" and parsed.hostname:
                external.add(link.split("#", 1)[0])
                continue
            if parsed.scheme or parsed.netloc or not link or parsed.path.startswith("/"):
                raise ValueError(f"Invalid link in {name}: {link}")
            path = normpath(join(dirname(name), unquote(parsed.path))) if parsed.path else name
            if path not in files:
                raise ValueError(f"Missing target in {name}: {link}")
            if path in ("reader.html", "reader.zh.html") and "file=" in parsed.query:
                query = parse_qs(parsed.query, keep_blank_values=True)
                source = query.get("file", [""])[0]
                line = re.fullmatch(r"L(\d+)", parsed.fragment)
                if not line or not 1 <= int(line[1]) <= locations.get(source, 0):
                    raise ValueError(f"Missing source location in {name}: {link}")
                if "to" in query:
                    end = query["to"][0]
                    if not (reaches(source, end) or reaches(end, source)):
                        raise ValueError(f"Missing import path in {name}: {link}")
            elif parsed.fragment:
                local[path].add(unquote(parsed.fragment))
    for name, targets in local.items():
        if missing := targets - pages[name]:
            raise ValueError(f"Missing anchors in {name}: {sorted(missing)}")
    verify_pins(external)
    return len(pages), total


def write(files, destination):
    path = Path(destination)
    target = path.resolve()
    if (
        target == ROOT
        or target in ROOT.parents
        or path.is_symlink()
        or (
            target.is_relative_to(ROOT)
            and target.relative_to(ROOT).parts[0]
            in {"atlas", ".git", ".github", "ci", "lean", "licenses", "preprints"}
        )
    ):
        raise ValueError("Choose a separate build directory")
    for name in files:
        if (
            not name
            or any(c in name for c in ("\\", ":"))
            or any(part in ("", ".", "..") for part in name.split("/"))
            or (target / name).resolve() != target / name
        ):
            raise ValueError(f"Unsafe build path: {name}")
    if target.exists():
        for f in target.rglob("*"):
            if (
                f.is_symlink()
                or f.resolve() != f
                or (f.is_file() and (f.relative_to(target).as_posix() not in files or f.stat().st_nlink != 1))
            ):
                raise ValueError(f"Use a clean build directory. Unexpected file: {f}")
    for name, contents in files.items():
        path = target / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(contents, bytes):
            path.write_bytes(contents)
        else:
            path.write_text(contents, encoding="utf-8", newline="\n")
