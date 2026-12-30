"""A local Lean source reader. Edges describe module imports, never proof-term dependencies."""

from collections import defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
from html import escape

from .data import ROOT, direct_imports, proofs, toolchain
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
        direct, external = [], []
        for imp in direct_imports(text):
            key = group, imp
            if group == proofs.NCI4 and (proofs.NCI3, imp) in ids:
                key = proofs.NCI3, imp
            if key in ids:
                direct.append(ids[key])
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


def reader(site, count):
    t, end = site.t, site.end
    title = t("Lean source reader", "Lean 源码阅读器")
    intro = t(
        "Inspect a source file, its declarations and its immediate module imports.",
        "查看源文件、已登记声明和模块之间的直接引用。",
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
    return site.page("reader", title, intro, body, ("module-index", "reader"))
