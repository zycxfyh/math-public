"""Resolve each record against its paper, source file and CI replay group."""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tomllib
from collections import defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path

import yaml

from .history import check_payload, classify, statement_index

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "ci"))
import catalog as proofs
import replay
import toolchain

REPO = "https://github.com/zycxfyh/math-public"
PAGES = "https://zycxfyh.github.io/math-public/"
RESEARCH_PATHS = ("lean/**/*.lean", "lean/*/README.md", "lean/*/*PUBLIC-VERIFICATION.json", "preprints/*/*")
ARCHIVE_REF = "91e00c65d5067c2d214cc8f310c8dca95d81833b"
# Explicit accepted import: native VERIFICATION ef0b2a3b4ba78ee51bfa2065457fec5c3b538d0418fe61a1e2fc4fdd1a739e52
# and its actual .ilean objects supply generated names and keyword ranges. The
# digest binds a public navigation-only projection, not new kernel authority.
GENERATED_INSTANCE_RECEIPTS = {
    "lean/q810-separation-query/append-only-original-counterexample/ATLAS-GENERATED-INSTANCES.json":
        "add24073099b9a6594de2efa38d8aabfe499ddc441e015784a4815c6fda96aef",
}
ANONYMOUS_INSTANCE = re.compile(r"^instance\s+(?=[:({\[])")
HEX_SHA = re.compile(r"[0-9a-f]{64}")
LINK = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:noncomputable|protected|private|public|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|corollary|structure|inductive|instance)\s+([\w.]+)"
)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8-sig")


def import_locations(text):
    """Use the replay parser and keep the first source line for each explicit import."""
    text = text.removeprefix("\ufeff")
    offsets = {}
    previous, line = 0, 1
    for match in replay.IMPORT.finditer(text):
        line += text.count("\n", previous, match.start())
        offsets.setdefault(match[1], line)
        previous = match.start()
    return offsets


def direct_imports(text):
    return sorted(import_locations(text))


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8").strip()


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def checked(path):
    file = (ROOT / path).resolve()
    if not file.is_relative_to(ROOT) or not file.is_file() or file.relative_to(ROOT).as_posix() != path:
        raise ValueError(f"Missing or invalid catalogue file: {path}")
    return file.relative_to(ROOT).as_posix()


def archive():
    manifest = json.loads(read("ARCHIVE-SNAPSHOT.json"))
    citation = yaml.safe_load(read("CITATION.cff"))
    if (
        manifest["sha256sums_sha256"] != digest("ARCHIVE-SHA256SUMS.txt")
        or manifest["repository"] != REPO
        or manifest["version"] != citation["version"]
        or ARCHIVE_REF not in citation["message"]
    ):
        raise ValueError("Review the archived release binding before building the catalogue")
    old = {f["path"]: f["sha256"] for f in manifest["files"]}
    checksums = {
        name: checksum
        for checksum, name in (line.split(maxsplit=1) for line in read("ARCHIVE-SHA256SUMS.txt").splitlines())
    }
    if old != checksums or len(old) != manifest["manifest_payload_count"]:
        raise ValueError("Archive file list and digests disagree")
    full = git("rev-parse", "--is-shallow-repository") == "false"
    prior = statement_index(check_payload(ROOT, ARCHIVE_REF, manifest)) if full else None
    return (
        {
            "ref": ARCHIVE_REF,
            "name": citation["version"],
            "doi": citation["doi"],
            "counts": manifest["source_counts"],
            "payload_verified": full,
            "payload_files": len(old),
            "payload_bytes": manifest["manifest_payload_bytes"],
        },
        old,
        prior,
    )


def paper_history():
    """Use actual Git dates. A shallow checkout can only pin files to its HEAD."""
    if git("rev-parse", "--is-shallow-repository") == "true":
        return {}
    history = {}
    commit = None
    blobs = {
        line.split("\t", 1)[1]: line.split()[2]
        for line in git("ls-tree", "-r", "HEAD", "--", "preprints/").splitlines()
    }
    for line in git(
        "log", "--format=%H %as", "--raw", "--no-abbrev", "--no-renames", "--", "preprints/**/paper.pdf"
    ).splitlines():
        if line.startswith(":"):
            metadata, path = line.split("\t", 1)
            if commit and blobs.get(path) == metadata.split()[3]:
                history.setdefault(path, commit)
        elif line:
            rev, date = line.split()
            commit = (rev, date)
    return history


def series(path):
    # Companion papers use either a subdirectory or a prefix (bipartite-v0.1).
    directory = Path(path).parent.relative_to("preprints")
    match = re.fullmatch(r"(?:(.+)-)?v(\d+)\.(\d+)", directory.name)
    if not match:
        raise ValueError(f"Unrecognized paper version {path}")
    prefix, major, minor = match.groups()
    key = "/".join([*directory.parts[:-1], *([prefix] if prefix else [])])
    return key, (int(major), int(minor))


def papers(old, revision):
    history = paper_history()
    by_family = defaultdict(lambda: defaultdict(dict))
    for file in sorted((ROOT / "preprints").rglob("paper.pdf")):
        path = file.relative_to(ROOT).as_posix()
        key, version = series(path)
        folder = Path(path).parent
        present = {p.name for p in file.parent.iterdir() if p.is_file()}
        if not {"VERSION.md", "ARTIFACT.md", "paper.tex"} <= present:
            raise ValueError(f"Missing paper assets at {folder}")
        note = read(folder / "VERSION.md")
        title = note.splitlines()[0].removeprefix("# ").strip()
        checksum = digest(file)
        if not title or checksum not in note:
            raise ValueError(f"Title or recorded PDF checksum mismatch at {folder}")
        if path in old and old[path] != checksum:
            raise ValueError(f"Previously archived PDF changed in place: {path}")
        versions = by_family[key.split("/")[0]][key]
        if version in versions:
            raise ValueError(f"Duplicate version for {key}: {version}")
        ref, date = history.get(path, (revision, None))
        if history and not date:
            raise ValueError(f"No published Git blob for {path}")
        versions[version] = {
            "title": title,
            "version": f"v{version[0]}.{version[1]}",
            "pdf": path,
            "sha256": checksum,
            "archived": path in old,
            "ref": ref,
            "date": date,
            "assets": sorted(
                present.intersection(
                    {"paper.typ", "paper.tex", "refs.bib", "references.bib", "VERSION.md", "ARTIFACT.md"}
                )
            ),
        }
    return {
        slug: [
            {"id": key, "versions": [versions[v] for v in sorted(versions, reverse=True)]}
            for key, versions in sorted(docs.items())
        ]
        for slug, docs in by_family.items()
    }


def contents(text):
    """Read the public editorial rows without rewriting the full scope or link labels."""
    subject = None
    for line in text.splitlines():
        if m := re.fullmatch(r"## (\d\d) - (.+)", line):
            subject = m.groups()
        if not re.match(r"\| \[[^\]]+\]\((?:preprints|lean)/", line):
            continue
        main, tags, scope, links = (s.strip() for s in line.strip("|").split("|"))
        (title, notes), *pdfs = LINK.findall(main)
        slug = Path(checked(notes)).parts[1]
        source_only = notes.startswith("lean/")
        if source_only != ("<br>Source only" in main) or source_only == bool(pdfs):
            raise ValueError(f"Review the source-only marker and PDF links for {slug}")
        tags = tags.split("<br>")
        category = next(i for i, t in enumerate(tags) if t.startswith("arXiv (proposed):"))
        msc = [re.findall(r"\d{2}[A-Z]\d{2}", t) for t in tags[:category]]
        if not subject or not msc or not all(msc) or not msc[0][0].startswith(subject[0]):
            raise ValueError(f"Invalid subject codes for {slug}")
        yield {
            "id": slug,
            "title": title,
            "notes": notes,
            "subject": subject[0],
            "discipline": subject[1],
            "scope": scope,
            "msc": msc,
            "categories": tags[category].split(": ")[1].split(" / "),
            "contributions": tags[category + 1].split(", "),
            "methods": tags[category + 2].split(", "),
            "recorded": int(re.match(r"Lean: (\d+) ", tags[category + 3])[1]),
            "latest": [checked(p) for _, p in pdfs],
            "evidence": [{"label": t, "file": checked(p)} for t, p in LINK.findall(links)],
        }


@cache
def source_lines(path):
    lines = read(path).splitlines()
    locations = defaultdict(list)
    for i, line in enumerate(lines):
        if match := DECL.match(line):
            locations[match[1].rsplit(".", 1)[-1]].append(i)
    return lines, locations


def generated_instances(formal_rows):
    """Resolve only explicitly admitted, source-bound Lean navigation ranges.

    The native collector and .ilean data identify generated kernel names; this
    consumer checks the immutable imported projection and actual source bytes.
    It does not infer names from text or substitute for the kernel replay.
    """
    locations = {}
    used_lines = set()
    registered = defaultdict(list)
    for row in formal_rows:
        registered[row["declaration"], "lean/" + row["file"]].append(row)
    for found in sorted((ROOT / "lean").rglob("ATLAS-GENERATED-INSTANCES.json")):
        nav_path = found.relative_to(ROOT).as_posix()
        def require(condition):
            if not condition:
                raise ValueError(f"Unvalidated generated instance navigation: {nav_path}")

        require(nav_path in GENERATED_INSTANCE_RECEIPTS and
                digest(checked(nav_path)) == GENERATED_INSTANCE_RECEIPTS[nav_path])
        nav = json.loads(read(nav_path))
        require(set(nav) == {"schema", "owner", "native_receipt_sha256", "native_verification_sha256",
                             "native_source_zip_sha256", "rows"} and
                nav["schema"] == "native-generated-instance-navigation-v1" and
                all(isinstance(nav[k], str) and HEX_SHA.fullmatch(nav[k]) for k in
                    ("native_receipt_sha256", "native_verification_sha256", "native_source_zip_sha256")))
        phase = found.parent
        owner = nav["owner"]
        require(proofs.tree(found) == owner)
        receipt_path = (phase / "NATIVE-PROOF-RECEIPT.json").relative_to(ROOT).as_posix()
        require(digest(checked(receipt_path)) == nav["native_receipt_sha256"])
        receipt = json.loads(read(receipt_path))
        require(receipt.get("status") == "NATIVE_WINDOWS_PASS" and
                all(receipt.get(k) == nav[k] for k in ("native_verification_sha256", "native_source_zip_sha256")))
        projections = list(phase.glob("*-PUBLIC-VERIFICATION.json"))
        require(len(projections) == 1)
        projection = json.loads(read(checked(projections[0].relative_to(ROOT).as_posix())))
        require(all(projection.get(k) == nav[k] for k in ("native_receipt_sha256", "native_source_zip_sha256")))
        require(isinstance(nav["rows"], list) and bool(nav["rows"]))
        for entry in nav["rows"]:
            require(set(entry) == {"name", "kind", "module", "file", "source_sha256", "ilean_sha256", "line", "range"}
                    and entry["kind"] == "instance" and
                    all(isinstance(entry[k], str) and HEX_SHA.fullmatch(entry[k]) for k in ("source_sha256", "ilean_sha256")))
            name, module, file = (entry[k] for k in ("name", "module", "file"))
            require(isinstance(name, str) and bool(name) and isinstance(module, str) and
                    re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", module) and file == module + ".lean")
            path = checked(f"lean/{owner}/{file}")
            key = name, path
            require(proofs.tree(ROOT / path) == owner and key not in locations and len(registered[key]) == 1)
            row = registered[key][0]
            projected = [r for r in projection["new_results"] if r.get("declaration") == name]
            require(len(projected) == 1 and projected[0].get("file") == file and
                    projected[0].get("source_sha256") == entry["source_sha256"] == digest(path) and
                    projected[0].get("axioms") == row["axioms"] and projected[0].get("sorry_count") == row["sorry_count"] == 0)
            sources = [r for r in receipt["new_sources"] if r.get("file") == file]
            require(len(sources) == 1 and sources[0].get("sha256") == entry["source_sha256"] and
                    sources[0].get("bytes") == (ROOT / path).stat().st_size)
            line, span = entry["line"], entry["range"]
            lines, positions = source_lines(path)
            require(type(line) is int and 1 <= line <= len(lines) and isinstance(span, list) and len(span) == 8 and
                    all(type(n) is int and n >= 0 for n in span) and span[0:2] == [line - 1, 0] and
                    span[4:] == [line - 1, 0, line - 1, 8] and line - 1 <= span[2] < len(lines) and
                    span[3] <= len(lines[span[2]].encode("utf-16-le")) // 2 and
                    (span[2] > line - 1 or span[3] >= 8) and
                    bool(ANONYMOUS_INSTANCE.match(lines[line - 1])) and not positions.get(name.rsplit(".", 1)[-1]) and
                    (path, line) not in used_lines)
            locations[key] = line - 1
            used_lines.add((path, line))
    return locations


def locate(name, path, generated=None):
    """A navigation aid only. The kernel audit checks the defining module separately."""
    lines, positions = source_lines(path)
    hits = positions[name.rsplit(".", 1)[-1]]
    generated_location = (generated or {}).get((name, path))
    if generated_location is not None:
        if hits:
            raise ValueError(f"Ambiguous named and generated source location for {name} in {path}")
        hits = [generated_location]
    if len(hits) != 1:
        raise ValueError(f"Expected one source location for {name} in {path}, got {hits}")
    start = hits[0]
    excerpt = []
    for line in lines[start : start + 10]:
        if not line.strip():
            break
        excerpt.append(line.rstrip())
        if ":=" in line or line.endswith(" where"):
            break
    return start + 1, "\n".join(excerpt)[:900]


def proof_index(old):
    groups = proofs.catalog()
    result = {}
    for name, group in sorted(groups.items()):
        version = toolchain.version(name)
        _, compiler, mathlib = toolchain.PINS[version]
        files = list(group.files.values()) + group.copies
        changed = [
            f.relative_to(ROOT).as_posix()
            for f in files
            if old.get(f.relative_to(ROOT).as_posix()) != digest(f)
        ]
        result[name] = {
            "id": name,
            "lean": version,
            "compiler": compiler,
            "mathlib": None if name == proofs.NCI3 else mathlib,
            "upstream": toolchain.EXTRA.get(name),
            "files": len(files),
            "results": len(group.results),
            "changed": sorted(changed),
        }
    return result


def bibliography(keys, sources):
    refs = []
    for key in keys:
        matches = [s for s in sources if s["id"].endswith(key)]
        if len(matches) != 1 or not matches[0]["id"].startswith("https://"):
            raise ValueError(f"Expected one secure bibliographic link ending in {key}")
        source = matches[0]
        refs.append({"title": source["title"], "url": source["id"], "authors": source.get("authors", [])})
    return refs


def collect():
    # Pin links only to committed source bytes. A docs-only commit need not change proof URLs.
    if git("status", "--porcelain", "--", *RESEARCH_PATHS, "lean/formalization.yaml"):
        raise ValueError("Commit the research files before assigning immutable source links")
    revision = git("log", "-1", "--format=%H", "--", *RESEARCH_PATHS)
    archived, old, prior = archive()
    docs = papers(old, revision)
    guides = tomllib.loads(read("atlas/families.toml"))
    groups = proof_index(old)
    formal = yaml.safe_load(read("lean/formalization.yaml"))
    targets = defaultdict(list)
    generated = generated_instances(formal["status"]["main_results"])
    for row in formal["status"]["main_results"]:
        path = "lean/" + row["file"]
        group = proofs.tree(ROOT / path)
        line, excerpt = locate(row["declaration"], path, generated)
        targets[group].append(
            {
                "name": row["declaration"],
                "file": path,
                "line": line,
                "group": group,
                "archive_delta": classify(prior, path, row),
                "axioms": row["axioms"],
                "sorry_count": row["sorry_count"],
                "excerpt": excerpt,
            }
        )
    archived["removed_records"] = (
        [{"file": p, "name": n} for p, n in sorted(prior)] if prior is not None else None
    )
    entries = []
    for row in contents(read("CONTENTS.md")):
        slug = row["id"]
        guide = guides.pop(slug)
        for field in ("zh", "lead", "summary", "summary_zh", "limit", "limit_zh"):
            if not guide.get(field, "").strip():
                raise ValueError(f"Missing {field} in the reading guide for {slug}")
        if not re.fullmatch(r"[a-z0-9-]+", slug) or not row["scope"] or not row["title"]:
            raise ValueError(f"Invalid family identity or missing scope: {slug}")
        roots = guide.pop("roots", [slug])
        names = [g for g in groups if g.split("/")[0] in roots]
        results = [d for g in names for d in targets.pop(g)]
        if len(results) != row.pop("recorded") or not row["evidence"]:
            raise ValueError(f"Review the declaration count and evidence for {slug} in CONTENTS.md")
        if sum(d["name"] == guide["lead"] for d in results) != 1:
            raise ValueError(f"Choose a unique lead for {slug}")
        documents = docs.pop(slug, [])
        if (
            [d["versions"][0]["pdf"] for d in documents] != row.pop("latest")
            or max(1, len(documents)) != len(row["msc"])
            or bool(documents) != row["notes"].startswith("preprints/")
            or (not documents and guide.get("note"))
        ):
            raise ValueError(f"Review document identities, latest PDF links and MSC codes for {slug}")
        for doc, codes in zip(documents, row["msc"]):
            doc["msc"] = codes
            doc["kind"] = "note" if guide.get("note") else "manuscript"
        refs = bibliography(guide.pop("sources"), formal["sources"])
        entries.append(
            dict(
                **row,
                **guide,
                references=refs,
                documents=documents,
                groups=[groups[g] for g in names],
                declarations=results,
            )
        )
    if guides or targets or docs or not entries:
        raise ValueError(
            f"Unassigned metadata, groups or documents: {list(guides)}, {list(targets)}, {list(docs)}"
        )
    all_docs = [d for f in entries for d in f["documents"]]
    totals = {
        "families": len(entries),
        "subjects": len({f["subject"] for f in entries}),
        "manuscripts": sum(d["kind"] == "manuscript" for d in all_docs),
        "notes": sum(d["kind"] == "note" for d in all_docs),
        "versions": sum(len(d["versions"]) for d in all_docs),
        "declarations": sum(len(f["declarations"]) for f in entries),
        "groups": len(groups),
        "sources": sum(g["files"] for g in groups.values()),
    }
    return {
        "schema": 1,
        "repository": REPO,
        "revision": revision,
        "registry_sha256": digest("lean/formalization.yaml"),
        "archive": archived,
        "totals": totals,
        "families": entries,
    }
