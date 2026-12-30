"""A local Lean source reader. Edges describe module imports, never proof-term dependencies."""

from collections import defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
from html import escape

from .data import ROOT, import_locations, proofs, toolchain
from .view import anchor, embedded, icon

CHUNK_BYTES = 256 * 1024
BUILTINS = {"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible"}


def sources(data, files):
    """Join CI module identities to the exact source bytes, and split text into lazy chunks."""
    groups = proofs.catalog()
    projects = {g["id"]: (f["id"], g["lean"]) for f in data["families"] for g in f["groups"]}
    decls = defaultdict(list)
    for family in data["families"]:
        for d in family["declarations"]:
            decls[d["file"]].append([d["line"], d["name"], anchor(d)])
    modules = sorted((group, key) for group, g in groups.items() for key in g.files)
    ids = {key: i for i, key in enumerate(modules)}
    rows, chunks, chunk = [], [], {}
    size = 0
    for i, (group, name) in enumerate(modules):
        path = groups[group].files[name]
        rel = path.relative_to(ROOT).as_posix()
        family, version = projects[group]
        raw = path.read_bytes()
        text = raw.decode("utf-8")
        if size and size + len(raw) > CHUNK_BYTES:
            chunks.append(chunk)
            chunk, size = {}, 0
        chunk[i] = text
        size += len(raw)
        direct, lines, external = [], [], []
        locations = import_locations(text)
        for imp in sorted(locations):
            key = group, imp
            if group == proofs.NCI4 and (proofs.NCI3, imp) in ids:
                key = proofs.NCI3, imp
            if key in ids:
                direct.append(ids[key])
                lines.append(locations[imp])
            else:
                prefix = imp.split(".", 1)[0]
                if prefix not in BUILTINS and prefix != toolchain.EXTRA.get(group, (None,))[0]:
                    raise ValueError(f"Unresolved import {imp} in {rel}")
                external.append(imp)
        rows.append(
            {
                "group": group,
                "module": name,
                "path": rel,
                "family": family,
                "lean": version,
                "sha256": sha256(raw).hexdigest(),
                "chunk": len(chunks),
                "imports": direct,
                "import_lines": lines,
                "lines": text.count("\n") + int(not text.endswith("\n")),
                "external": external,
                "declarations": sorted(decls.pop(rel, [])),
            }
        )
    if decls:
        raise ValueError(f"Unmapped declaration sources: {list(decls)}")
    # Fail the build on an import cycle. The separate hosted replay resolves upstream packages.
    TopologicalSorter({i: row["imports"] for i, row in enumerate(rows)}).prepare()
    chunks.append(chunk)
    for i, block in enumerate(chunks):
        files[f"source/{i}.js"] = "globalThis.LeanText=" + embedded(block) + ";\n"
    index = embedded({"revision": data["revision"], "modules": rows})
    files["modules.json"] = index + "\n"
    files["module-index.js"] = "globalThis.LeanIndex=" + index + ";\n"
    return len(modules)


def path_picker(site):
    t = site.t
    return f'''<details id="paths" class="needs-js" hidden>
<summary><strong>{t("Trace module imports", "追踪模块引用")}</strong>
<span id="path-summary"></span>{icon("down")}</summary>
<div class="path-tools">
<div class="path-tabs">
<button id="path-deps" aria-pressed="true">{t("Imports", "引用了")} <span></span></button>
<button id="path-users" aria-pressed="false">{t("Imported by", "被引用于")} <span></span></button>
</div>
<p>{t("Current module", "当前模块")} <code id="path-root"></code></p>
</div>
<div class="path-grid">
<div class="path-picker">
<div class="path-filter">
<label class="search">{icon("search")}<span class="sr">{t("Find a connected file", "查找相连的文件")}</span>
<input type="search" id="path-search" autocomplete="off"
 placeholder="{t("Module or declaration…", "模块或声明名…")}"></label>
<label class="select"><span class="sr">{t("Number of imports", "最少引用次数")}</span>
<select id="path-depth"></select>{icon("down")}</label>
</div>
<div class="path-caption" role="status" id="path-count"></div>
<ul id="path-choices"></ul>
<button class="textlink" id="path-more">{t("Show more", "加载更多")}</button>
</div>
<div class="path-output">
<p id="path-error" role="alert" hidden></p>
<div id="path-display">
<div id="path-result" role="status"></div>
<ol id="path-steps"></ol>
<div class="path-actions">
<form id="path-number">
<button id="path-prev" type="button" aria-label="{t("Previous path", "上一条路径")}">{icon("prev")}</button>
<label><span class="sr">{t("Path number", "路径序号")}</span>
<input inputmode="numeric" pattern="[1-9][0-9]*" id="path-rank" required></label>
<span id="path-total"></span>
<button type="submit" id="path-go">{t("Go", "跳转")}</button>
<button id="path-next" type="button" aria-label="{t("Next path", "下一条路径")}">{icon("next")}</button>
</form>
<div class="links"><button id="path-save" class="textlink">{icon("download")}JSON</button>
<button id="path-copy" class="copy textlink">{icon("copy")}{t("Copy link", "复制链接")}</button></div>
</div>
</div>
</div></div>
<p class="path-info">{
        t(
            "Each step opens an explicit import line. The order follows the source files. These paths do not identify the lemmas used by an individual theorem.",
            "每一步都按源码中的 import 方向排列。点击行号即可打开相应语句。模块之间的引用关系不能说明某条定理具体用了哪些引理。",
        )
    }</p></details>'''


def reader(site, count):
    t, end = site.t, site.end
    title = t("Lean source reader", "Lean 源码阅读器")
    intro = t(
        "Inspect declarations and trace the shortest import paths between Lean files.",
        "阅读已登记声明，追踪 Lean 文件之间最短的引用路径。",
    )
    groups = sorted(g["id"] for f in site.families for g in f["groups"])
    options = "".join(f"<option>{escape(g)}</option>" for g in groups)
    body = f'''<div class="subnav"><a href="index{end}" id="reader-back">{icon("prev")}{
        t("Catalogue", "研究目录")
    }</a>
<a href="modules.json" download>{icon("download")}{t("Module index", "模块索引")} · JSON</a></div>
<div class="reader-head"><h1>{title}</h1><span class="eyebrow">{count:,} {t("modules", "个模块")} · {
        len(groups)
    } {t("groups", "个证明组")}</span></div>
<noscript>{
        t(
            "Use JavaScript to open local sources or follow the direct GitHub links in the catalogue.",
            "请启用 JavaScript 查看本地源码，或从研究目录直接打开 GitHub 源码。",
        )
    }</noscript>
<p role="alert" id="reader-error" hidden></p>
{path_picker(site)}
<div class="reader needs-js">
<div class="rail">
<div class="lookup">
{site.search(t("Search modules", "搜索模块"), t("File or declaration…", "文件或声明名…"))}
<label class="select"><span class="sr">{t("Limit to a group", "限定证明组")}</span>
<select id="project"><option value="">{t("All proof groups", "全部证明组")}</option>{options}</select>{
        icon("down")
    }</label>
</div>
<div id="matches" hidden><div class="match-head"><span role="status" id="results-count"></span>
<button id="reset-search" class="textlink">{t("Clear", "清空")}</button></div>
<ul class="file-nav" id="found"></ul><button class="btn" id="more">{t("Show more", "加载更多")}</button></div>
<div id="outline">
<details open><summary>{
        t("Declarations", "已登记声明")
    } <span id="n-names"></span></summary><ul id="names" class="file-nav"></ul></details>
<details open><summary>{
        t("Imports", "引用模块")
    } <span id="n-deps"></span></summary><ul id="deps" class="file-nav"></ul></details>
<details><summary>{
        t("Imported by", "被引用于")
    } <span id="n-users"></span></summary><ul id="users" class="file-nav"></ul></details>
<details><summary>{
        t("External imports", "外部引用")
    } <span id="n-external"></span></summary><ul id="external" class="file-nav"></ul></details>
</div></div>
<section class="source-panel">
<div class="source-head"><div><div class="eyebrow" id="project-name"></div><h2 id="filename">{
        t("Loading source…", "载入源码中…")
    }</h2></div>
<div class="links"><a href="{site.data["repository"]}" id="origin">GitHub{icon("out")}</a>
<button class="copy" id="copy-source" data-copy="raw-code">{icon("copy")}{
        t("Copy file", "复制文件")
    }</button></div></div>
<div class="source-meta"><form id="go"><label for="lineno">{t("Line", "行号")}</label>
<input id="lineno" type="number" min="1" value="1" required><button id="jump" aria-label="{
        t("Go to line", "跳至指定行")
    }">{icon("arrow")}</button></form>
<span id="line-count"></span><label class="wrap-lines"><input type="checkbox" id="wrap-lines">{
        t("Wrap lines", "自动换行")
    }</label>
<span id="hash-status" role="status"></span></div>
<div class="source-scroll" tabindex="0" role="region" aria-label="{
        t("Lean source text", "Lean 源码")
    }" lang="en" dir="ltr">
<pre id="source"></pre></div><code id="raw-code" hidden></code>
<div class="source-foot"><a id="family-link" href="index{end}">{
        t("Research notes & scope", "研究说明与结论范围")
    }{icon("arrow")}</a>
<span id="pinned-path"></span></div></section>
</div>
<div class="reader-note"><p>{
        t(
            "Arrows follow direct module imports in the repository. They do not identify which lemmas a proof actually uses. The checksum checks the loaded file against the bundled index. See the replay guide for kernel checks.",
            "这里展示仓库中的模块引用关系。具体证明使用了哪些引理，需要进一步检查证明项。摘要核对仅比较当前源码与随附索引。内核检查方式见回放说明。",
        )
    }</p>
<a href="verification{end}">{t("Verification", "验证与归档")}{icon("arrow")}</a></div>'''
    return site.page("reader", title, intro, body, ("module-index", "paths", "path-ui", "reader"))
