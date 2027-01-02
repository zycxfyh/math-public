"""Static, bilingual reading paths. JavaScript enhances search and the experiments."""

import json
from collections import Counter
from html import escape as esc
from pathlib import Path
from urllib.parse import quote

from .data import PAGES, REPO

DISCIPLINES = {
    "03": "数理逻辑与基础",
    "46": "泛函分析",
    "05": "组合数学与图论",
    "06": "序、格与有序结构",
    "11": "数论",
    "13": "交换代数",
    "17": "非结合代数",
    "20": "群论",
    "51": "几何与度量空间",
    "60": "概率论与随机过程",
    "52": "离散几何",
    "68": "计算机科学与算法",
    "82": "统计力学",
    "94": "信息与编码理论",
    "26": "实函数与不等式",
    "37": "动力系统",
    "91": "博弈论",
}
TAGS = {
    "progress/refinement": "推进与改进",
    "exact characterization": "精确刻画",
    "auxiliary formalization": "辅助形式化",
    "reproof": "另一种证明",
    "certified computation": "可核验计算",
    "answer/refutation": "回答与反驳",
    "deductive structural": "结构推导",
    "finite certificate": "有限证书",
    "computational search": "计算搜索",
}
LABS = {
    "cayley": ("Cayley graphs", "Cayley 图"),
    "cube": ("Four-cube covers", "四维立方体覆盖"),
    "shores": ("Balanced partitions", "平衡分割"),
    "clique": ("Six-clique challenge", "六点团挑战"),
}
ICONS = {
    "arrow": '<path d="M4 12h15m-6-6 6 6-6 6"/>',
    "play": '<circle cx="12" cy="12" r="9"/><path d="M10 8.5l5.5 3.5-5.5 3.5Z" fill="currentColor"/>',
    "next": '<path d="m9 5 7 7-7 7"/>',
    "prev": '<path d="m15 5-7 7 7 7"/>',
    "out": '<path d="M6 18 18 6M7 6h11v11"/>',
    "pdf": '<path d="M6 2h8l5 5v15H5V2Zm7 0v6h6M9 13h6m-6 4h4"/>',
    "search": '<circle cx="10.5" cy="10.5" r="6.8"/><path d="m16 16 5 5"/>',
    "copy": '<rect x="8" y="8" width="12" height="13" rx="2"/><path d="M15 5V3H4v13h1"/>',
    "check": '<path d="m4 12 5 5L20 6"/>',
    "close": '<path d="m5 5 14 14M5 19 19 5"/>',
    "lab": '<path d="M9 3h6m-5 0v7l-6 10h16l-6-10V3M8 14h8"/>',
    "down": '<path d="m5 9 7 7 7-7"/>',
    "download": '<path d="M12 3v12m-5-5 5 5 5-5M4 15v5h16v-5"/>',
    "print": '<path d="M7 8V3h10v5M7 17H3V8h18v9h-4m-10-4h10v8H7z"/>',
}


def icon(name):
    return (
        '<svg class="icon" aria-hidden="true" viewBox="0 0 24 24" fill="none" '
        'stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">'
        + ICONS[name]
        + "</svg>"
    )


def blob(ref, path, line=None):
    return f"{REPO}/blob/{ref}/{quote(path)}" + (f"#L{line}" if line else "")


def pdf(v):
    return f"https://raw.githubusercontent.com/zycxfyh/math-public/{v['ref']}/{v['pdf']}"


def anchor(d):
    # The same declaration can exist in independent Lean projects.
    return "decl-" + d["group"].replace("/", "--") + "-" + d["name"]


def embedded(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")


def bibtex(doc, v):
    key = "".join(c for c in doc["id"] + v["version"] if c.isalnum())
    fields = [("title", "{" + v["title"] + "}"), ("version", v["version"])]
    if v["date"]:
        fields.append(("year", v["date"][:4]))
    fields.extend(
        [
            ("url", REPO + "/tree/" + v["ref"] + "/" + str(Path(v["pdf"]).parent.as_posix())),
            ("note", "Version " + v["version"] + ", PDF SHA-256 " + v["sha256"]),
        ]
    )
    return "@misc{" + key + ",\n" + ",\n".join(f"  {k} = {{{s}}}" for k, s in fields) + "\n}"


def lab_for(data, lab):
    (f,) = [f for f in data["families"] if f.get("lab") == lab]
    return f


def label(f, key, zh):
    if not zh:
        return f[key]
    return f["zh"] if key == "title" else f[key + "_zh"]


def new_files(f):
    return [p for g in f["groups"] for p in g["changed"]]


def new_papers(f):
    return [v for d in f["documents"] for v in d["versions"] if not v["archived"]]


def updated(f):
    return bool(
        new_files(f)
        or new_papers(f)
        or any(d["archive_delta"] in ("added", "changed") for d in f["declarations"])
    )


def keywords(f):
    """One human-readable search vocabulary for both languages, the site and the CLI."""
    return " ".join(
        [
            f["id"],
            f["title"],
            f["zh"],
            DISCIPLINES[f["subject"]],
            f["discipline"],
            f["scope"],
            f["summary"],
            f["summary_zh"],
            f["limit"],
            f["limit_zh"],
            f["documents"][0]["kind"] if f["documents"] else "source-only 仅源码",
            *f["categories"],
            *f["contributions"],
            *f["methods"],
            *(TAGS[tag] for tag in f["methods"] + f["contributions"]),
            *(code for codes in f["msc"] for code in codes),
            *(r["title"] + " " + " ".join(r["authors"]) + " " + r["url"] for r in f["references"]),
            *(v["title"] + " " + v["version"] for d in f["documents"] for v in d["versions"]),
            *(g["lean"] for g in f["groups"]),
        ]
    )


class Site:
    def __init__(self, data, zh=False):
        self.data = data
        self.ref = data["revision"]
        self.families = data["families"]
        self.totals = data["totals"]
        self.zh = zh
        self.end = ".zh.html" if zh else ".html"

    def t(self, en, zh):
        return zh if self.zh else en

    def text(self, f, key="title"):
        return esc(label(f, key, self.zh))

    def subject(self, f):
        return esc(self.t(f["discipline"], DISCIPLINES[f["subject"]]))

    def resource(self, path, value):
        return f'<a href="{blob(self.ref, path)}">{esc(value)}{icon("out")}</a>'

    def page(self, slug, title, description, body, scripts=(), active=None):
        t, end = self.t, self.end
        base = "../" if "/" in slug else ""
        home = base + "index" + end
        lang = t("en", "zh-Hans")
        other = slug.split("/")[-1] + t(".zh.html", ".html")
        english = PAGES + (slug + ".html" if slug != "index" else "")
        chinese = PAGES + slug + ".zh.html"
        canonical = t(english, chinese)
        feed_link = ""
        if self.data["archive"]["payload_verified"]:
            feed_link = f'<link rel="alternate" type="application/atom+xml" href="{base}updates.atom" title="Proof Atlas · Research updates">'
        nav = ""
        for key, name in [
            ("index", t("Catalogue", "研究目录")),
            ("experiments", t("Experiments", "交互实验")),
            ("reader", "Lean"),
            ("verification", t("Verification", "验证与归档")),
        ]:
            active_attr = ' aria-current="page"' if (active or slug) == key else ""
            nav += f'<a href="{base}{key}{end}"{active_attr}>{name}</a>'
        assets = "".join(f'<script src="{base}{name}.js" defer></script>' for name in ("site", *scripts))
        if slug == "reader":
            assets = '<link rel="stylesheet" href="reader.css">' + assets
        if slug in ("echo", "detective", "film", "beyond", "lights"):
            assets = f'<link rel="stylesheet" href="{slug}.css">' + assets
        return f'''<!doctype html>
<html lang="{lang}">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<meta name="referrer" content="no-referrer">
<meta name="description" content="{esc(description)}">
<meta property="og:title" content="{esc(title)} · Proof Atlas">
<meta property="og:description" content="{esc(description)}">
<meta property="og:type" content="website">
<meta property="og:url" content="{canonical}">
<meta property="og:site_name" content="Proof Atlas">
<meta property="og:image" content="{PAGES}preview.png">
<meta property="og:image:width" content="1280">
<meta property="og:image:height" content="640">
<meta property="og:image:alt" content="{t("Proof Atlas, with a 38-vertex Cayley graph with 114 edges", "Proof Atlas 和一张具有 38 个顶点、114 条边的 Cayley 图")}">
<meta name="twitter:card" content="summary_large_image">
<link rel="canonical" href="{canonical}">
<link rel="alternate" hreflang="en" href="{english}">
<link rel="alternate" hreflang="zh-Hans" href="{chinese}">
<link rel="alternate" hreflang="x-default" href="{english}">
{feed_link}
<link rel="alternate" type="application/json" href="{base}catalog.json" title="Research catalogue">
<link rel="icon" type="image/svg+xml" href="{base}mark.svg">
<link rel="stylesheet" href="{base}site.css">
<title>{esc(title)} · Proof Atlas</title>
{assets}
</head>
<body data-page="{slug}" data-ref="{self.ref}">
<a class="skip" href="#main">{t("Skip to content", "跳至正文")}</a>
<header><div class="wrap mast">
<a class="brand" href="{home}"><img src="{base}mark.svg" alt="" width="34" height="34">Proof Atlas</a>
<nav aria-label="{t("Main", "主导航")}">{nav}</nav>
<div class="tools"><a class="lang" href="{other}" lang="{t("zh-Hans", "en")}" hreflang="{t("zh-Hans", "en")}">{t("中文", "English")}</a>
<a class="gh" href="{REPO}">GitHub{icon("out")}</a></div>
</div></header>
<main id="main" class="wrap">{body}</main>
<footer><div class="wrap foot">
<div><strong>Proof Atlas</strong> <span> / </span> {t("A mathematics collection maintained by Zihan Xi.", "Zihan Xi 维护的数学研究集。")}
<br>{t("AI-assisted research. Verification applies to specific statements.", "AI 辅助研究。验证范围限于各条具体声明。")}</div>
<div class="footlinks"><a href="{base}updates{end}">{t("Updates", "研究动态")}</a>
<a href="{base}overview{end}">{t("Print guide", "打印导读")}</a>
<a href="{base}catalog.json">JSON</a><a href="{REPO}/tree/{self.ref}">{t("Sources", "研究源码")} · {self.ref[:7]}</a>
<a href="{base}NOTICE.txt">{t("Credits & rights", "署名与许可")}</a></div></div></footer>
</body></html>
'''

    def search(self, name, hint):
        return f'''<label class="search"><span class="sr">{name}</span>{icon("search")}
<input type="search" id="search" placeholder="{hint}" autocomplete="off" spellcheck="false">
<kbd>/</kbd></label>'''

    def select(self, name, label, choices):
        opts = "".join(f'<option value="{esc(k)}">{esc(v)}</option>' for k, v in choices)
        return f'''<label class="select"><span class="sr">{label}</span>
<select id="{name}"><option value="">{label}</option>{opts}</select>{icon("down")}</label>'''

    def hero(self):
        t, n, end = self.t, self.totals, self.end
        numbers = [
            (n["families"], t("Research families", "研究专题")),
            (n["versions"], t("PDF versions", "PDF 版本")),
            (n["declarations"], t("Lean declarations", "Lean 声明")),
        ]
        stats = "".join(f"<div><dt>{k}</dt><dd>{v:,}</dd></div>" for v, k in numbers)
        documents = t(
            f'{n["manuscripts"]} research manuscripts and {n["notes"]} technical notes; '
            "individual versions and exact proof scopes are listed separately.",
            f'{n["manuscripts"]} 篇研究稿与 {n["notes"]} 篇技术说明；各版本与精确证明范围单独列出。',
        )
        return f'''<section class="hero research-hero">
<div class="intro"><div class="eyebrow">Zihan Xi <b> / </b> {t("Research collection", "研究集")}</div>
<h1>{t("Mathematics", "数学研究")}</h1>
<p>{t("Mathematical research, versioned manuscripts, and exact Lean proof scopes.", "数学研究、稿件版本与精确的 Lean 证明范围。")}</p>
<dl class="stats">{stats}</dl>
<p class="research-documents">{documents}</p>
<div class="research-links">
<a class="textlink" href="#catalogue">{t("Results by subject", "按学科浏览结论")}{icon("arrow")}</a>
<a class="textlink" href="overview{end}">{t("Overview", "研究导读")}{icon("arrow")}</a>
<a class="textlink" href="reader{end}">{t("Lean catalogue", "Lean 目录")}{icon("arrow")}</a>
<a class="textlink" href="updates{end}">{t("Version history", "版本历史")}{icon("arrow")}</a>
<a class="textlink" href="verification{end}">{t("Verification and citations", "验证与引用")}{icon("arrow")}</a>
</div></div></section>'''

    def showcase_hero(self):
        t = self.t
        return f'''<section class="hero showcase-hero">
<div class="intro"><div class="eyebrow">Zihan Xi <b> / </b> {t("Research collection", "研究集")}</div>
<h2>{t("Explore finite examples", "探索有限实例")}</h2>
<p>{t("Read a result, inspect its Lean proof, or explore a finite example in your browser.", "阅读研究结论，查看对应的 Lean 证明，在浏览器里动手检验有限实例。")}</p>
<div class="intro-stories"><a class="textlink" href="echo{self.end}">{t("Play the two clocks puzzle", "玩一局「两只钟，谁先露馅？」")}{icon("arrow")}</a>
<a class="textlink" href="film{self.end}">{icon("play")}{t("Watch the proof", "看短片")} · 1:36</a></div></div>
<figure class="hero-figure">
<a class="graph-link" href="cayley{self.end}" aria-label="{t("Open the Cayley graph experiment", "打开 Cayley 图实验")}">
<img src="graph-0.svg" width="340" height="340" alt="{t("Cayley graph on 21 vertices", "21 个顶点的 Cayley 图")}" id="hero-graph"></a>
<figcaption><span class="kicker">{t("Erdős #934", "Erdős 934 号问题")}</span>
<div id="graph-label" aria-live="polite"><strong>ℤ / 21ℤ</strong><span>±1, ±6</span></div>
<div class="stepper needs-js"><button id="prev" aria-label="{t("Previous graph", "上一张图")}">{icon("prev")}</button>
<span id="step">1 / 4</span><button id="next" aria-label="{t("Next graph", "下一张图")}">{icon("next")}</button></div>
<a class="textlink" id="hero-lab" href="cayley{self.end}">{t("Explore graph", "探索此图")}{icon("arrow")}</a></figcaption>
</figure></section>'''

    def catalogue(self):
        t, end = self.t, self.end
        subjects = {f["subject"]: self.subject(f) for f in self.families}
        filters = [
            self.select(
                "subject", t("Subject", "学科"), [(s, f"{s} · {name}") for s, name in subjects.items()]
            )
        ]
        for field, prompt in [
            ("methods", t("Method", "方法")),
            ("contributions", t("Contribution", "贡献类型")),
        ]:
            keys = sorted({k for f in self.families for k in f[field]})
            filters.append(self.select(field, prompt, [(k, self.t(k.capitalize(), TAGS[k])) for k in keys]))
        n = self.totals
        tabs = [
            ("", t("All", "全部"), n["families"]),
            (
                "manuscript",
                t("With papers", "含论文"),
                sum(bool(f["documents"]) and not f.get("note") for f in self.families),
            ),
            ("note", t("Notes", "技术说明"), sum(bool(f.get("note")) for f in self.families)),
            ("source", t("Source only", "仅源码"), sum(not f["documents"] for f in self.families)),
            ("lab", t("Interactive", "可交互"), len(LABS)),
            ("new", t("Since batch01", "归档后更新"), sum(updated(f) for f in self.families)),
        ]
        buttons = "".join(
            f'<button data-kind="{k}" aria-pressed="{str(not k).lower()}">{text} <span>{num}</span></button>'
            for k, text, num in tabs
        )
        body = (
            self.hero()
            + f"""<section class="library" id="catalogue">
<div class="section-head"><h2>{t("Catalogue", "研究目录")}</h2>
<div class="links"><a class="textlink" href="updates{end}">{t("Updates", "研究动态")}{icon("arrow")}</a>
<a class="textlink" href="overview{end}">{icon("print")}{t("Print guide", "打印导读")}</a></div></div>
<div class="needs-js">
<div class="searchbar">{self.search(t("Search the catalogue", "检索目录"), t("Title, problem, MSC, Lean name…", "标题、问题、MSC、Lean 声明名…"))}
{"".join(filters)}</div>
<div class="bar"><div class="tabs">{buttons}</div>
<div class="search-status"><span class="counter" id="count" role="status"></span>
<button id="reset-all" hidden>{icon("close")}{t("Reset", "重置")}</button></div></div></div>
<div class="empty" id="empty" hidden><h3>{t("No matching families", "未找到匹配的研究专题")}</h3>
<p>{t("Try a shorter name or remove a filter.", "可尝试较短的关键词或移除筛选条件。")}</p>
<button class="btn" id="clear">{t("Clear search and filters", "清除搜索与筛选")}</button></div>"""
        )
        index = []
        for subject, name in subjects.items():
            members = [f for f in self.families if f["subject"] == subject]
            body += f'''<section class="subject" data-subject="{subject}">
<h3><span>{subject}</span>{name}<small>{len(members)}</small></h3>'''
            for f in members:
                slug = f["id"]
                docs = f["documents"]
                declarations = f["declarations"]
                index.append(
                    {
                        "id": slug,
                        "text": keywords(f),
                        "subject": subject,
                        "methods": f["methods"],
                        "contributions": f["contributions"],
                        "kind": docs[0]["kind"] if docs else "source",
                        "lab": bool(f.get("lab")),
                        "new": updated(f),
                        "decls": [[d["name"], d["file"], anchor(d)] for d in declarations],
                    }
                )
                item = f"r/{slug}{end}"
                pdfs = "".join(
                    f'<a class="doclink" href="{d["versions"][0]["pdf"]}" '
                    f'aria-label="PDF{(" " + str(i)) if len(docs) > 1 else ""} · {esc(d["versions"][0]["title"])}">'
                    f"{icon('pdf')} PDF{(' ' + str(i)) if len(docs) > 1 else ''}</a>"
                    for i, d in enumerate(docs, 1)
                )
                lab = ""
                if not docs:
                    pdfs = f'<span class="source-only">{t("Source only", "仅源码")}</span>'
                if f.get("lab"):
                    lab = f'<a class="lablink" href="{f["lab"]}{end}">{icon("lab")}{t("Experiment", "实验")}</a>'
                body += f'''<article class="item" id="{slug}">
<div class="msc">{f["msc"][0][0]}{lab}</div>
<div class="desc"><h4><a href="{item}">{self.text(f)}{icon("arrow")}</a></h4>
<p>{self.text(f, "summary")}</p><div class="hits" hidden></div></div>
<div class="quick">{pdfs}<a href="{item}#lean">{len(declarations)} Lean{icon("next")}</a></div>
</article>'''
            body += "</section>"
        body += f'</section><script type="application/json" id="index">{embedded(index)}</script>'
        return self.page(
            "index",
            t("Mathematics", "数学研究"),
            t(
                "Mathematics research with versioned manuscripts and pinned Lean proofs.",
                "可查阅论文版本、精确范围和 Lean 证明源码的数学研究集。",
            ),
            body,
            ("catalogue",),
        )

    def version(self, doc, v, newest, index):
        t = self.t
        directory = v["pdf"].rsplit("/", 1)[0]
        links = {
            "paper.tex": "LaTeX",
            "paper.typ": "Typst",
            "references.bib": t("References", "参考文献"),
            "refs.bib": t("References", "参考文献"),
            "VERSION.md": t("Version notes", "版本说明"),
            "ARTIFACT.md": t("Evidence", "证据记录"),
        }
        assets = "".join(
            f'<a href="{blob(self.ref, directory + "/" + name)}">{text}</a>'
            for name, text in links.items()
            if name in v["assets"]
        )
        marker = (
            t("In batch01", "已收录于 batch01") if v["archived"] else t("Outside batch01", "未收录于 batch01")
        )
        key = f"paper-{index}-{v['version']}"
        return f'''<details class="version" id="{key}"{" open" if newest else ""}>
<summary><span class="vnum">{v["version"]}</span> {v["date"] or ""} <span class="archive">{marker}</span>{icon("down")}</summary>
<div class="vdata"><h4 lang="en">{esc(v["title"])}</h4>
<div class="links"><a class="doclink" href="../{v["pdf"]}">{icon("pdf")} PDF</a>
<a href="{pdf(v)}">{t("Pinned PDF", "固定版本 PDF")}{icon("out")}</a>{assets}</div>
<details class="citation"><summary>{t("Cite this version", "引用此版本")} · BibTeX {icon("down")}</summary>
<p>{t("Generated from version metadata. Preserve the original problem credits in the research notes.", "由版本元数据生成。引用时请保留研究说明所列的原问题署名。")}</p>
<pre id="bib-{key}">{esc(bibtex(doc, v))}</pre>
<button class="copy needs-js" data-copy="bib-{key}">{icon("copy")} {t("Copy BibTeX", "复制 BibTeX")}</button></details>
<div class="digest">PDF SHA-256 <code>{v["sha256"]}</code></div></div></details>'''

    def declaration(self, d):
        t = self.t
        name, key = esc(d["name"]), anchor(d)
        display = name.replace(".", ".<wbr>").replace("_", "_<wbr>")
        axioms = ", ".join(d["axioms"]) or t("none recorded", "未使用公理")
        flag = {
            "added": t("Added after batch01", "归档后新增记录"),
            "changed": t("Record changed after batch01", "归档后记录有变"),
        }.get(d["archive_delta"], "")
        return f'''<details class="decl" id="{key}" data-group="{esc(d["group"])}" data-n="{len(d["axioms"])}" data-delta="{d["archive_delta"]}">
<summary><code>{display}</code>{icon("down")}</summary>
<div><p class="metadata">{t("Source excerpt", "源码节选")} · {esc(d["group"])}{" · " + flag if flag else ""}</p>
<pre lang="en"><code>{esc(d["excerpt"])}</code></pre>
<p>{t("Axioms", "公理")} <code>{axioms}</code> · sorry = {d["sorry_count"]}</p>
<div class="links"><a href="{blob(self.ref, d["file"], d["line"])}">{esc(Path(d["file"]).name)}#L{d["line"]}{icon("out")}</a>
<a href="../reader{self.end}?file={quote(d["file"])}#L{d["line"]}">{t("Read locally", "本地阅读")}{icon("arrow")}</a>
<a class="permalink" href="#{key}">{t("Link to declaration", "声明链接")}</a>
<button class="copy needs-js" data-name="{name}">{icon("copy")}{t("Copy name", "复制名称")}</button></div>
</div></details>'''

    def replay(self, group):
        t = self.t
        name = group["id"]
        lean, mathlib = group["compiler"], group["mathlib"]
        pins = f'<a href="https://github.com/leanprover/lean4/commit/{lean}">Lean {group["lean"]} · {lean[:8]}</a>'
        if mathlib:
            pins += f'<a href="https://github.com/leanprover-community/mathlib4/commit/{mathlib}">Mathlib · {mathlib[:8]}</a>'
        if group["upstream"]:
            dep, project, ref = group["upstream"]
            pins += f'<a href="https://github.com/{project}/tree/{ref}">{dep} · {ref[:8]}</a>'
        return f'''<div class="group"><a href="{REPO}/tree/{self.ref}/lean/{name}"><code>{name}</code>{icon("out")}</a>
<p>{group["files"]} {t("source files", "个源文件")} · {group["results"]} {t("declarations", "条声明")}</p>
<div class="links">{pins}</div></div>'''

    def family(self, f):
        t, end = self.t, self.end
        (lead,) = [d for d in f["declarations"] if d["name"] == f["lead"]]
        kind = t("Technical note", "技术说明") if f.get("note") else t("Research manuscript", "研究论文")
        lab = f.get("lab")
        lab_link = f'<a class="btn" href="../{lab}{end}">{icon("lab")}{t(*LABS[lab])}</a>' if lab else ""
        codes = " · ".join(", ".join(m) for m in f["msc"])
        count = len(f["declarations"])
        first = f["documents"][0]["versions"][0] if f["documents"] else None
        refs = "".join(
            f'''<li><a href="{esc(r["url"])}" lang="en">{esc(r["title"])}{icon("out")}</a>
<small>{esc(", ".join(r["authors"]))}</small></li>'''
            for r in f["references"]
        )
        if not refs and first:
            for asset in first["assets"]:
                if asset.endswith(".bib"):
                    note = t("Background references (BibTeX)", "背景文献（BibTeX）")
                    path = first["pdf"].rsplit("/", 1)[0] + "/" + asset
                    refs += f"<li>{self.resource(path, note)}</li>"
        evidence = "".join(f"<li>{self.resource(e['file'], e['label'])}</li>" for e in f["evidence"])
        docs = ""
        if first:
            primary = f'<a class="btn primary" href="../{first["pdf"]}">{icon("pdf")}{t("Read PDF", "阅读 PDF")} · {first["version"]}</a>'
            papers_label = t("Papers", "文献")
            papers_heading = t("Documents & versions", "文献与版本")
        else:
            primary = f'<a class="btn primary" href="../reader{end}?file={quote(lead["file"])}#L{lead["line"]}">{t("Open in reader", "打开源码阅读器")}{icon("arrow")}</a>'
            papers_label = t("Sources", "源码")
            papers_heading = t("Source-only release", "源码发布")
            docs = f"<p>{t('This project publishes Lean sources and a verification record. No manuscript is listed.', '此专题发布了 Lean 源码和核验记录，当前没有论文版本。')}</p>"
            docs += f'<div class="links">{self.resource(f["notes"], t("Build notes", "编译说明"))}'
            for e in f["evidence"]:
                if e["file"].endswith(".json"):
                    docs += self.resource(e["file"], t("Verification record", "核验记录"))
            docs += "</div>"
        for i, doc in enumerate(f["documents"], 1):
            versions = doc["versions"]
            docs += f"""<div class="paper"><h3>{kind} {i if len(f["documents"]) > 1 else ""}</h3>
{"".join(self.version(doc, v, j == 0, i) for j, v in enumerate(versions))}</div>"""
        conditions = f["methods"] + f["contributions"]
        tags = " · ".join(t(k, TAGS[k]) for k in conditions)
        groupfilter = (
            self.select(
                "group", t("All proof groups", "全部证明组"), [(g["id"], g["id"]) for g in f["groups"]]
            )
            if len(f["groups"]) > 1
            else ""
        )
        axfilter = self.select(
            "axioms",
            t("All axiom sets", "全部公理集"),
            [
                (str(k), t(f"{k} axioms", f"{k} 条公理"))
                for k in sorted({len(d["axioms"]) for d in f["declarations"]})
            ],
        )
        periods = Counter(d["archive_delta"] for d in f["declarations"])
        choices = [
            (key, f"{title} · {periods[key]}")
            for key, title in [
                ("added", t("Added since batch01", "归档后新增")),
                ("changed", t("Changed records", "有变化的记录")),
                ("same", t("Unchanged records", "未变化的记录")),
            ]
            if periods[key]
        ]
        period = (
            self.select("period", t("All records", "全部记录"), choices)
            if periods["added"] or periods["changed"]
            else ""
        )
        body = f'''<div class="subnav"><a href="../index{end}#{f["id"]}" class="back">{icon("prev")}{
            t("Catalogue", "研究目录")
        }</a>
<a href="#papers">{papers_label}</a><a href="#lean">Lean · {count}</a><a href="#replay">{
            t("Replay", "复现")
        }</a></div>
<section class="family-head"><p class="eyebrow">{self.subject(f)} <b> / </b> {f["msc"][0][0]}</p>
<h1>{self.text(f)}</h1><p class="dek">{self.text(f, "summary")}</p>
<div class="actions">{primary}
<a class="btn" href="{blob(self.ref, lead["file"], lead["line"])}">{t("View Lean source", "查看 Lean 源码")}{
            icon("out")
        }</a>{lab_link}</div>
</section><div class="reading">
<div class="col"><section class="boundary"><h2>{t("Scope", "结论范围")}</h2><p>{self.text(f, "limit")}</p>
<details><summary>{t("Full catalogue entry", "完整英文目录说明")}{icon("down")}</summary>
<p lang="en">{esc(f["scope"])}</p></details></section>
<section><h2>{t("A starting declaration", "从这条声明开始")}</h2>
<a href="#{anchor(lead)}" class="mono-link">{esc(lead["name"])}</a>
<pre class="lead" lang="en"><code>{esc(lead["excerpt"])}</code></pre>
<div class="links"><a href="{blob(self.ref, lead["file"], lead["line"])}">{esc(Path(lead["file"]).name)}#L{
            lead["line"]
        }{icon("out")}</a>
<a href="../reader{end}?file={quote(lead["file"])}#L{lead["line"]}">{t("Read locally", "本地阅读")}{
            icon("arrow")
        }</a>
<a href="../verification{end}">{t("What was checked?", "验证了什么？")}</a></div></section>
<section id="papers"><h2>{papers_heading}</h2>{docs}</section></div>
<aside><section><h2>{t("Research notes", "研究说明")}</h2>
<p>{self.resource(f["notes"], t("Problem, results and prior work", "问题、结论与前人工作"))}</p>
<ul class="sources">{refs}</ul></section>
<section><h2>{t("Subject & methods", "学科与方法")}</h2>
<p>MSC2020 · {codes}</p><p>{t("Proposed arXiv", "建议 arXiv 分类")} · {" / ".join(f["categories"])}</p><p>{
            tags
        }</p></section>
<section><h2>{t("Proof & evidence", "证明与核验材料")}</h2>
<ul class="sources">{evidence}</ul></section>
</aside></div>
<section class="registry" id="lean"><div class="section-head"><h2>{
            t("Lean declarations", "Lean 声明")
        }</h2><span class="counter" id="count" role="status">{count}</span></div>
<p>{
            t(
                "Expand a name for its source excerpt and recorded axioms. Use the linked file for local notation and hypotheses.",
                "展开声明可查看源码节选和已记录公理。局部记号和上下文假设请以链接中的完整源文件为准。",
            )
        }</p>
<div class="searchbar needs-js">{
            self.search(
                t("Find a declaration", "查找声明"), t("Declaration or source file…", "声明或文件名…")
            )
        }{groupfilter}{period}{axfilter}
<button class="btn" id="clear">{t("Reset", "重置")}</button></div>
<div id="empty" class="empty" hidden>{
            t("No declarations match. Try resetting the filters.", "没有匹配声明，请尝试重置筛选。")
        }</div>
{"".join(self.declaration(d) for d in f["declarations"])}</section>
<section class="registry" id="replay"><h2>{t("Replay groups", "回放组")}</h2>
<p>{
            t(
                "Select the group name in the GitHub workflow. These are compiler and library pins. A listing here does not record a fresh replay.",
                "在 GitHub 工作流中选择相应的组名。下方列出编译器和库的固定版本，是否重新回放需查看运行记录。",
            )
        }</p>
<div class="links"><a href="{REPO}/blob/main/ci/README.md">{t("Replay instructions", "回放说明")}{
            icon("out")
        }</a>
<a href="{REPO}/actions/workflows/lean.yml">{t("Workflow runs", "运行记录")}{icon("out")}</a></div>
<div class="groups">{"".join(self.replay(g) for g in f["groups"])}</div></section>'''
        return self.page(
            "r/" + f["id"],
            label(f, "title", self.zh),
            label(f, "summary", self.zh),
            body,
            ("declarations",),
            active="index",
        )

    def verification(self):
        t, end = self.t, self.end
        arch, n = self.data["archive"], self.totals
        changed = ""
        for f in self.families:
            files, papers = new_files(f), new_papers(f)
            if not updated(f):
                continue
            documents = "".join(f'<a href="{v["pdf"]}">{icon("pdf")} PDF {v["version"]}</a>' for v in papers)
            statuses = Counter(d["archive_delta"] for d in f["declarations"])
            for key, term in [
                ("added", t("added records", "条新增记录")),
                ("changed", t("changed records", "条变更记录")),
            ]:
                if statuses[key]:
                    documents += f'<a href="r/{f["id"]}{end}?period={key}#lean">{statuses[key]} {term}{icon("arrow")}</a>'
            links = "".join(f"<li>{self.resource(p, Path(p).name)}</li>" for p in files)
            diff = (
                f"""<details><summary>{len(files)} {t("new or changed Lean files", "个新增或变化的 Lean 文件")}{icon("down")}</summary>
<ul class="sources">{links}</ul></details>"""
                if files
                else ""
            )
            changed += f"""<article class="change"><h3><a href="r/{f["id"]}{end}">{self.text(f)}{icon("arrow")}</a></h3>
<div class="links">{documents}</div>{diff}</article>"""
        if arch["payload_verified"]:
            total = arch["payload_files"]
            removed = len(arch["removed_records"])
            note = t(
                f"All {total:,} archived files matched the release manifest. Records are compared by path and full declaration name, then by axiom set and sorry count. Removed records: {removed}. A new record may describe earlier work.",
                f"归档清单中的 {total:,} 个文件均已逐项核对。按文件路径和完整声明名匹配记录，再比较公理集与 sorry 计数。移除记录 {removed} 条。新增记录也可能对应早期工作。",
            )
        else:
            note = t(
                "The checkout is shallow. Archive contents and changes to individual declaration records could not be verified.",
                "当前克隆缺少完整历史，无法核验归档文件和逐条声明变化。",
            )
        compare = [
            ("Research manuscripts", "研究论文", "research_manuscripts", "manuscripts"),
            ("Technical notes", "技术说明", "technical_notes", "notes"),
            ("PDF versions", "PDF 版本", "primary_pdf_versions", "versions"),
            ("Lean files", "Lean 文件", "physical_lean_sources", "sources"),
            (
                "Recorded declarations",
                "已登记声明",
                "catalogued_standard_axiom_zero_sorry_declarations",
                "declarations",
            ),
        ]
        table = "".join(
            f'<tr><th scope="row">{t(en, cn)}</th><td>{arch["counts"][old]:,}</td><td>{n[new]:,}</td></tr>'
            for en, cn, old, new in compare
        )
        sets = Counter(tuple(sorted(d["axioms"])) for f in self.families for d in f["declarations"])
        axioms = "".join(
            f'<tr><th scope="row">{", ".join(k) or t("Empty set", "空集")}</th><td>{num:,}</td></tr>'
            for k, num in sets.most_common()
        )
        heading = t("Verification & archive", "验证与归档")
        desc = t(
            "Read the formal statement and its hypotheses before applying a result. A declaration count measures the catalogue, not how much of an open problem is solved.",
            "引用结论前请阅读正式声明及其前提。声明条数记录目录规模，不能衡量开放问题的解决程度。",
        )
        body = f'''<div class="family-head"><div class="eyebrow">Lean 4 <b> / </b> {
            t("Evidence", "证据")
        }</div>
<h1>{heading}</h1><p class="dek">{desc}</p></div>
<div class="reading"><div class="col">
<section><h2>{t("Three checks with different meanings", "三种检查各自说明什么")}</h2>
<h3>01 · {t("Catalogue integrity", "目录完整性")}</h3>
<p>{
            t(
                "The build checks current source manifests, file paths, PDF digests, toolchain pins, and declaration records. The line numbers are navigation aids. Run these checks with Python 3.11+ and PyYAML.",
                "构建时检查当前源码清单、文件路径、PDF 摘要、工具链版本和声明记录。行号用于定位。以下命令需要 Python 3.11 及以上版本和 PyYAML。",
            )
        }</p>
<pre><code>python -B ci/catalog.py
python -B -m atlas check</code></pre>
<h3>02 · {t("Lean kernel replay", "Lean 内核回放")}</h3>
<p>{
            t(
                "For a selected group, the hosted workflow checks the defining modules and exact axiom sets, exports the declarations and replays their dependencies with LeanChecker. A run can reuse compiled dependencies. Choose fresh to rebuild the group.",
                "对于选定的证明组，托管工作流检查定义模块和精确公理集，导出声明，再使用 LeanChecker 回放其依赖。运行时可能复用编译缓存，选择 fresh 可重新编译该组。",
            )
        }</p>
<p>{
            t(
                "A historical receipt describes the sources and pins it names. To establish a new replay, check the run, commit and group together. A passing plan alone only checks metadata and source integrity.",
                "历史记录对应其中指定的源码和版本。确认新回放时须同时核对运行记录、提交和证明组。仅计划任务通过只能确认元数据和源码完整性。",
            )
        }</p>
<div class="links"><a href="{REPO}/actions/workflows/lean.yml">{t("Workflow runs", "工作流记录")}{
            icon("out")
        }</a>
<a href="{REPO}/blob/main/ci/README.md">{t("Replay guide", "回放指南")}{icon("out")}</a></div>
<h3>03 · {t("Mathematical review", "数学审阅")}</h3>
<p>{
            t(
                "ChatGPT contributed to research, formal proofs, checking and manuscript preparation. Human review, priority, fidelity to a paper, and any uncompiled interface are separate questions. Read the research notes for attribution and scope.",
                "ChatGPT 参与了研究、形式化证明、检查与论文准备。人工审阅、优先权、与论文的对应性及未编译接口仍需单独确认。署名与结论范围见各项研究说明。",
            )
        }</p>
<p>{
            t(
                "Browser experiments evaluate finite examples with local code. They do not run the Lean kernel.",
                "网页实验使用本地代码计算有限实例，不运行 Lean 内核。",
            )
        }</p></section>
<section id="archive"><h2>{t("What changed since batch01?", "batch01 之后有哪些变化？")}</h2>
<p>{
            t(
                "The version DOI identifies the archived snapshot only. This comparison checks the file bytes of current PDFs and Lean sources against its manifest. Other edits are visible in Git.",
                "版本 DOI 仅对应归档快照。此处按归档清单核对当前 PDF 和 Lean 源文件的字节，其他改动请查看 Git 历史。",
            )
        }</p>
<table><thead><tr><th>{t("Collection", "研究集")}</th><th>batch01</th><th><a href="{REPO}/tree/{self.ref}">{
            self.ref[:7]
        }</a></th></tr></thead>
<tbody>{table}</tbody></table><p>{note}</p>{changed}
<div class="links"><a href="changes.json" download>{icon("download")}{
            t("Download changes", "下载变更记录")
        } · JSON</a>
<a href="{REPO}/compare/{arch["ref"]}...{self.ref}">{t("Full Git comparison", "完整 Git 对比")}{
            icon("out")
        }</a>
{self.resource("ARCHIVE-SNAPSHOT.json", t("Archive manifest", "归档清单"))}</div></section>
</div><aside>
<section><h2>{t("Cite the snapshot", "引用快照")}</h2>
<p><a href="https://doi.org/{arch["doi"]}">{arch["doi"]}{icon("out")}</a></p>
<p><a href="{REPO}/releases/tag/{arch["name"]}">{arch["name"]}</a></p>
<p>{
            t(
                "For a later result, cite the specific paper version and proof commit instead. Credit the original mathematical sources.",
                "引用后续成果请指明论文版本和证明提交，并注明原始数学来源。",
            )
        }</p>
<div class="links">{self.resource("CITATION.cff", "CITATION.cff")}
<a href="NOTICE.txt">{t("Current credits & rights", "当前署名与许可")}</a></div></section>
<section><h2>{t("Recorded axiom sets", "已记录公理集")}</h2>
<table><thead><tr><th>{t("Set", "集合")}</th><th>{t("Count", "条数")}</th></tr></thead><tbody>{
            axioms
        }</tbody></table>
<p>{
            t(
                "Each listed declaration has zero recorded sorry placeholders. Counts include historical records and auxiliary declarations.",
                "每条登记声明的 sorry 占位符记录均为零。数量包括历史记录与辅助声明。",
            )
        }</p>
<a href="formalization.yaml" download>{icon("download")} formalization.yaml</a>
<div class="digest">SHA-256 <code>{self.data["registry_sha256"]}</code></div></section>
<section><h2>{t("For reuse", "机器可读数据")}</h2>
<div class="links"><a href="catalog.json">{
            icon("download")
        } catalog.json</a><a href="catalog.schema.json">JSON Schema</a><a href="citations.bib">BibTeX</a></div>
<p>{
            t(
                "Use group and declaration name together as the key. Different groups can use the same Lean name.",
                "使用证明组与声明名的组合作为标识。独立证明组可能使用相同的 Lean 名称。",
            )
        }</p>
<p>{
            t(
                "Public access does not grant a blanket redistribution license. The applicable upstream terms remain in force.",
                "公开访问不代表授予统一的再分发许可。各上游条款继续有效。",
            )
        }</p></section>
</aside></div>'''
        return self.page("verification", heading, desc, body)

    def example_box(self):
        t = self.t
        f = lab_for(self.data, "cayley")
        doi = self.data["archive"]["doi"]
        return f'''<section class="guide-example"><img src="graph-0.svg" width="180" height="180"
alt="{t("Cayley graph modulo 21 with steps one and six", "模 21、步长为 1 和 6 的 Cayley 图")}">
<div><span class="eyebrow">{t("A worked example · Erdős 934", "读图示例 · Erdős 第 934 题")}</span>
<h2>{t("Counting the 42 edges", "数一数这 42 条边")}</h2>
<p>{
            t(
                "Join each residue modulo 21 to its neighbours at distances ±1 and ±6. Each of the 21 vertices has degree four, so there are 21 × 4 / 2 = 42 edges. Showing that no graph in the stated class has more edges requires a separate proof.",
                "把模 21 的每个剩余类与相差 ±1、±6 的邻点相连。21 个顶点的度数都是 4，每条边计了两次，所以共有 21 × 4 / 2 = 42 条边。要说明题设范围内没有更多边的图，还需要单独证明上界。",
            )
        }</p>
<div class="links"><a href="{blob(self.ref, f["notes"])}">{t("Hypotheses and proof", "假设与证明")}{
            icon("arrow")
        }</a></div></div></section>
<div class="edition"><b>{t("Citing a result", "引用研究成果")}</b>
<p>{
            t(
                "Give the paper version and exact proof commit. The DOI below identifies batch01 only. Credit the original work listed in the notes.",
                "请注明文献版本与证明提交号，并保留原始工作的署名。下方 DOI 只对应 batch01 归档。",
            )
        }</p>
<a href="https://doi.org/{doi}">{doi}</a></div>'''

    def overview(self):
        t = self.t
        # Paper and proof links in the print edition must be absolute and immutable.
        n = self.totals
        title = t("Mathematics", "数学研究")
        intro = t(
            f"{n['families']} families across {n['subjects']} subjects. Each entry links to a starting Lean declaration and the latest paper versions where available.",
            f"{n['subjects']} 个学科方向，共 {n['families']} 个研究专题。每项都链接至一条代表性 Lean 声明，已发布文献的专题另附最新版本。",
        )
        body = f"""<div class="actions no-print"><button data-print class="btn primary">{icon("print")}{t("Print or save PDF", "打印或另存 PDF")}</button>
<a href="index{self.end}">{t("Back to catalogue", "返回目录")}</a></div>"""
        # Five entries per printed page with space for two documents and longer titles.
        groups = [self.families[i : i + 5] for i in range(0, len(self.families), 5)]
        headings = {
            ("05", "06"): t("Graphs and order", "图论与序结构"),
            ("11", "13"): t("Number theory and algebra", "数论与代数"),
            ("13", "17", "51", "52"): t("Algebra and geometry", "代数与几何"),
            ("68", "91"): t("Algorithms and games", "算法与博弈"),
        }
        for i, group in enumerate(groups, 1):
            subjects = tuple(dict.fromkeys(f["subject"] for f in group))
            heading = (
                self.subject(group[0])
                if len(subjects) == 1
                else headings.get(subjects, "MSC " + " · ".join(subjects))
            )
            body += f"""<section class="sheet">
<div class="sheet-top"><b><img src="mark.svg" width="24" height="24" alt="">Proof Atlas</b><span>Zihan Xi · {t("Reading guide", "阅读导览")} · {i:02d} / {len(groups):02d}</span></div>
<h1>{title} <small> / {heading}</small></h1>
<p>{intro if i == 1 else t("The highlighted declaration is one entry point. Follow the notes for full hypotheses, related work and scope.", "所列声明是进入证明的一条路径。完整假设、相关工作与结论范围见研究说明。")}</p>"""
            for f in group:
                lead = next(d for d in f["declarations"] if d["name"] == f["lead"])
                documents = " ".join(
                    f'<a href="{pdf(doc["versions"][0])}">PDF {j if len(f["documents"]) > 1 else ""} · {doc["versions"][0]["version"]}</a>'
                    for j, doc in enumerate(f["documents"], 1)
                )
                kind = t("Note", "技术说明") if f.get("note") else t("Manuscript", "论文")
                if not f["documents"]:
                    kind = t("Source only", "仅源码")
                body += f'''<article><span class="eyebrow">{f["msc"][0][0]} · {self.subject(f)} · {kind}</span>
<h2>{self.text(f)}</h2><p>{self.text(f, "summary")} {self.text(f, "limit")}</p>
<div class="links">{documents}<a href="{blob(self.ref, lead["file"], lead["line"])}">Lean · L{lead["line"]}</a>
<a href="{blob(self.ref, f["notes"])}">{t("Notes & credits", "说明与署名")}</a></div></article>'''
            if i == len(groups) and len(group) <= 3:
                body += self.example_box()
            body += f'''<div class="sheet-bottom"><a href="{REPO}/tree/{self.ref}">zycxfyh/math-public · {self.ref[:10]}</a> <span>{t("AI-assisted research · Scope-specific checks", "AI 辅助研究 · 验证限于各项声明")}</span></div></section>'''
        return self.page("overview", title, intro, body)
