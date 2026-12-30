"""A bounded, file-based research journal. Never infer mathematical progress from a diff."""

import re
from collections import Counter
from datetime import UTC, datetime
from html import escape
from xml.etree import ElementTree as ET

from .data import PAGES, REPO, RESEARCH_PATHS, git
from .view import icon

LIMIT = 50
KINDS = {
    "pdf": ("Paper PDFs", "论文 PDF"),
    "lean": ("Lean files", "Lean 文件"),
    "other": ("Other files", "其他材料"),
}


def recent(data):
    if not data["archive"]["payload_verified"]:
        return []
    roots = {g["id"].split("/")[0]: f["id"] for f in data["families"] for g in f["groups"]}
    roots.update({f["id"]: f["id"] for f in data["families"]})
    # Paths cannot contain NUL. The extra NUL before each commit separates records even
    # when a subject or filename contains punctuation. No identities or bodies are copied.
    log = git(
        "log",
        "--format=%x00%H %cI %s",
        "-z",
        "--name-only",
        "--no-renames",
        "--no-merges",
        f"--max-count={LIMIT}",
        "--",
        *RESEARCH_PATHS,
    )
    rows = []
    for record in log.strip("\0").split("\0\0") if log else ():
        header, names = record.split("\0", 1)
        sha, stamp, title = header.split(" ", 2)
        if not re.fullmatch("[0-9a-f]{40}", sha):
            raise ValueError("Invalid research history identifier")
        timestamp = datetime.fromisoformat(stamp).astimezone(UTC).isoformat().replace("+00:00", "Z")
        kinds, families = Counter(), set()
        for name in names.removeprefix("\n").split("\0"):
            slug = name.split("/")[1]
            if slug in roots:
                families.add(roots[slug])
            kinds[
                "lean" if name.endswith(".lean") else "pdf" if name.endswith("/paper.pdf") else "other"
            ] += 1
        rows.append(
            {
                "sha": sha,
                "time": timestamp,
                "title": re.sub(r"[\x00-\x1f\ufffe\uffff]", " ", title).strip() or sha[:10],
                "kinds": dict(kinds),
                "families": sorted(families),
            }
        )
    return rows


def xml(root):
    ET.indent(root, space="  ")
    return ET.tostring(root, xml_declaration=True, encoding="utf-8") + b"\n"


def feed(rows):
    root = ET.Element("feed", xmlns="http://www.w3.org/2005/Atom")
    ET.SubElement(root, "title").text = "Proof Atlas · Research updates"
    ET.SubElement(ET.SubElement(root, "author"), "name").text = "Proof Atlas"
    ET.SubElement(root, "id").text = PAGES + "updates.atom"
    ET.SubElement(root, "link", href=PAGES + "updates.atom", rel="self", type="application/atom+xml")
    ET.SubElement(root, "link", href=PAGES + "updates.html", rel="alternate", type="text/html")
    ET.SubElement(root, "updated").text = max(row["time"] for row in rows)
    for row in rows:
        entry = ET.SubElement(root, "entry")
        link = REPO + "/commit/" + row["sha"]
        ET.SubElement(entry, "id").text = link
        ET.SubElement(entry, "title").text = row["title"]
        ET.SubElement(entry, "link", href=link, rel="alternate", type="text/html")
        ET.SubElement(entry, "updated").text = row["time"]
        for slug in row["families"]:
            ET.SubElement(entry, "category", term=slug)
        parts = [f"{KINDS[key][0]} changed: {count}" for key, count in row["kinds"].items()]
        ET.SubElement(entry, "summary").text = ". ".join(parts + row["families"]) + "."
    return xml(root)


def sitemap(files):
    root = ET.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
    for name in sorted(files):
        if name.endswith(".html"):
            ET.SubElement(ET.SubElement(root, "url"), "loc").text = PAGES + (
                "" if name == "index.html" else name
            )
    return xml(root)


def journal(site, rows):
    t, end = site.t, site.end
    title = t("Research updates", "研究动态")
    about = t(
        "Follow changes to papers, Lean sources and research notes. Select a commit to read its diff.",
        "跟踪论文、Lean 源码和研究说明的变化。点开提交可查看逐行差异。",
    )
    heading = f"""<div class="subnav"><a class="back" href="index{end}">{icon("prev")}{t("Catalogue", "研究目录")}</a>
<a href="verification{end}">{t("Compare with batch01", "与 batch01 归档比较")}{icon("arrow")}</a></div>
<div class="family-head"><div class="eyebrow">Git <b> / </b> {t("Public history", "公开记录")}</div>
<h1>{title}</h1><p class="dek">{about}</p></div>"""
    if not rows:
        warning = t(
            "Build with full Git history to read the journal.", "此版本未包含历史。请在完整克隆中构建。"
        )
        return site.page("updates", title, about, heading + f"<p>{warning}</p>")
    families = {f["id"]: f for f in site.families}
    items = []
    for row in rows:
        sha, stamp = row["sha"], row["time"]
        labels = "".join(
            f"<span><b>{count}</b> {t(*KINDS[key])}</span>" for key, count in row["kinds"].items()
        )
        links = "".join(
            f'<a href="r/{slug}{end}">{site.text(families[slug])}{icon("arrow")}</a>'
            for slug in row["families"]
        )
        items.append(f'''<article class="event" data-areas="{" ".join(row["families"])}" data-kinds="{" ".join(row["kinds"])}">
<time datetime="{stamp}">{stamp[:10]} <span>{stamp[11:16]} UTC</span></time>
<div><h2 lang="en"><a href="{REPO}/commit/{sha}">{escape(row["title"])}{icon("out")}</a></h2>
<div class="tally"><code>{sha[:10]}</code>{labels}</div><div class="links">{links}</div></div></article>''')
    slugs = sorted({slug for row in rows for slug in row["families"]})
    areas = [(slug, t(families[slug]["title"], families[slug]["zh"])) for slug in slugs]
    choices = [(key, t(*label)) for key, label in KINDS.items()]
    note = t(
        f"Up to {LIMIT} recent non-merge commits, in Git order. Counts refer to files touched, including deletions. Commit titles are quoted from Git. A change can be a correction or a revision of earlier work.",
        f"按 Git 顺序展示最近至多 {LIMIT} 次非合并提交。数字表示涉及的文件数，含删除。标题保留提交原文。改动可能是修订或勘误。",
    )
    body = f'''{heading}<section class="journal" aria-label="{title}">
<div class="feed"><p>{note}</p><div class="actions"><a href="updates.atom">{t("Atom feed", "Atom 订阅")}</a>
<button class="btn copy needs-js" data-name="{PAGES}updates.atom">{icon("copy")}{t("Copy feed URL", "复制订阅地址")}</button></div></div>
<div class="needs-js"><div class="searchbar">
{site.search(t("Search updates", "搜索动态"), t("Title, project, commit…", "标题、专题、提交编号…"))}
{site.select("area", t("All projects", "全部专题"), areas)}{site.select("kind", t("All files", "全部材料"), choices)}
</div><div class="bar"><span role="status" class="counter" id="matches"></span>
<button class="textlink" id="reset">{t("Clear filters", "清除筛选")}</button></div></div>
{"".join(items)}<p id="nothing" hidden>{t("No matching commits. Try fewer filters.", "没有匹配的提交，请减少筛选条件。")}</p>
<div class="actions"><a href="{REPO}/commits/main/">{t("Full history on GitHub", "在 GitHub 查看全部历史")}{icon("out")}</a></div></section>'''
    return site.page("updates", title, about, body, ("journal",))
