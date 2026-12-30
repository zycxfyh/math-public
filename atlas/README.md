# Proof Atlas

The earlier visual introduction is preserved as a separate [English showcase](SHOWCASE.md) and [中文展示页](SHOWCASE.zh-CN.md). The repository and research catalogue start with the results; experiments remain available on their own page.

[Collection](../README.md) · [Overview PDF](../overview.pdf) · [Results](../CONTENTS.md) · [Version history](../history.md) · [Four-cube census](COVERS.md) · [中文使用说明](#中文使用说明)

A bilingual static reader for the mathematical collection. Follow a
question to its exact scope, manuscript versions, named Lean declarations
and pinned source lines. The four experiments run in the browser.
The site uses local HTML, CSS, JavaScript and SVG, without a server,
analytics, remote fonts or a build-time JavaScript framework.

## Open the site

Read [Proof Atlas in English](https://zycxfyh.github.io/math-public/) or
[中文图谱](https://zycxfyh.github.io/math-public/index.zh.html).

If you have the `proof-atlas` artifact from a successful [build](../.github/workflows/atlas.yml),
extract the entire directory and open `index.html` or `index.zh.html`.
To build the same site, use Git, Python 3.11+ and PyYAML. Run the commands
at the root of a full Git clone, keeping the original file bytes.

```sh
python -B -m atlas build
```

Open `_site/index.html`. All versioned PDFs, local Lean modules and
experiments work offline. The GitHub links, external references and
pinned links in the A4 print guide need a connection.
No Lean installation or Node packages are needed to read or build.

## Four experiments

In [The Seventh Light](https://zycxfyh.github.io/math-public/lights.html)
two colours can reach the same vertex without a pin. Play the
[Markdown edition](lights/PLAY.md), try the other 17 boards and inspect
the [uniqueness proof and local tools](lights/README.md).

The [96-second film](https://zycxfyh.github.io/math-public/film.html) has a
synthesized score, a transcript and eight jumps into the
[two clocks puzzle](https://zycxfyh.github.io/math-public/echo.html).
[Design a test](https://zycxfyh.github.io/math-public/detective.html?n=25&k=7#board),
[score all 22 sizes](https://zycxfyh.github.io/math-public/beyond.html) and
then construct a counterexample beyond the range you checked.
The [companion](echo/README.md) includes two independent Lean files,
record checkers and nine optional local MCP tools.

| File in the built site | Try this | What is checked |
| --- | --- | --- |
| `cayley.html?graph=1` | Switch between the 21-vertex examples. | From zero they have 84 and 86 closed walks of length seven. Select an edge to see distances in the line graph. |
| `cube.html?mask=0357&mode=minimum` | Switch between the original row and the computed minimum. | Two overlapping traces cover the same seven vertices as three disjoint ones. [Method and complete distribution](COVERS.md) |
| `shores.html?k=3&m=621&p=3` | Change the part size from 621 to 622. | The maximizing shore sizes change from 384 and 1479 to 933 alone. Integer dynamic programming checks the candidate reduction. |
| [`clique.html?five=1&ring=1`](https://zycxfyh.github.io/math-public/clique.html?five=1&ring=1) | Remove one hypothesis. Can the graph still be connected? | Inspect an explicit 55-vertex graph with 110 edges. The browser checks degrees, connectivity, induced claws, separated triangles and six-cliques. |

The Lean example for the missing triangle condition consists of fourteen
disjoint four-cliques. The connected ring is an additional computation.
Both exhibit a failure without that condition. Neither establishes that
the numerical threshold is sharp.

Share a URL on the web or copy a relative name and parameters offline.
Each experiment exports its current result as JSON. The cube export
retains the original `planes` alongside the `supplemental` calculation.
For partitions, exact large integers are decimal strings in the export.
These finite experiments do not run the Lean kernel.

**Four problems on one sheet.** Print the [English](figures/challenges.pdf)
or [Chinese](figures/challenges.zh-CN.pdf) PDF on A4 paper, double-sided,
flipping on the long edge. Cut along the dashed lines. The back of each
card gives an argument or a calculation and a link to the same example.
The second page mirrors the columns for duplex printing. Its QR codes
and links require a connection. In the offline edition, use the file
named under each code and enter the settings on the card.

**Pick a vertex in three dimensions.** Open the
[0357 model](https://zycxfyh.github.io/math-public/cube.html?mask=0357&mode=minimum&view=3d)
or choose **Rotate in 3D** in the four-cube experiment. Drag the model
or use the arrow buttons. Select a bead or its numbered button to toggle
the vertex. Export the resulting graph as a binary STL, in millimetres.
The browser draws the actual triangles and works offline.
[How to read the projection](COVERS.md#count-the-vertices-in-three-dimensions).

**Share a worked example.** Choose **Save PNG** to draw the current
diagram with its parameters, research revision and a QR code. The
1600 × 900 card is generated locally, even from an offline copy.
Scanning opens the live edition at the same settings. The QR contains
only the public site URL, language and validated experiment options.
Use the JSON export for the numerical data and the Git revision
for an immutable reference.

The local QR encoder is the unmodified `js/dist/qrcode.js` from
[qrcode-generator 2.0.4](https://github.com/kazuhikoarase/qrcode-generator/tree/83b7e8fe3fddd3b0368dbafd6ce56995bd25e3c8)
([MIT](../licenses/qrcode-generator-MIT.txt)). Regression tests decode the
downloaded PNGs with an independent, test-only reader and replay the parameters.

## Follow the research

The [research log](https://zycxfyh.github.io/math-public/updates.html)
and [Atom feed](https://zycxfyh.github.io/math-public/updates.atom) cover
up to 50 recent non-merge commits that touch Lean sources, project READMEs,
public verification records or files in manuscript projects. The web page
filters by project, file type and search terms. A match for a file type
includes a mixed commit. Counts include deletions, with renames counted
as a removal and an addition. Commit timestamps are displayed in UTC.

Use a full Git clone. A shallow copy omits the historical entries and feed.
The source links use the original public GitHub repository. Language
alternates, canonical links, the feed and `sitemap.xml` refer to the public
edition at `https://zycxfyh.github.io/math-public/`. A fork that publishes
its own collection should review the URLs in [data.py](data.py) and both
READMEs, plus the independent archive and attribution bindings.

## Search and reuse

Press `/` to focus the search field. Combine the search with subject,
method and contribution filters. Open a result to filter its declarations
by Lean name, path, axiom count or proof group. Language switching
preserves the current query and selected declaration. Without JavaScript
the research entries, document versions and source excerpts remain readable.

The **Lean** tab opens a local source reader. Jump from a declaration to
its highlighted line or search across projects. Direct imports and
reverse links navigate between repository modules. They describe file
dependencies, with no per-theorem dependency claim. The two vendored
Mathlib comparison copies stay outside the module index. When Web Crypto
is available, the reader compares the loaded bytes with their SHA-256
in the index. This consistency check does not authenticate the index.

Open **Trace module imports** in the reader to find files that a module
imports, directly or indirectly, or to follow imports in reverse.
Filter by minimum hop count, file or declaration. For example,
`reader.html?to=lean/p064-exact-cover4/CoverTable.lean&route=17` starts
at the default `OriginalCover4` module. There are 17 shortest paths to the
table. Each passes through four explicit imports. Select a line number
to open the corresponding statement or export the path as JSON.

The browser counts shortest paths with exact integers during a
breadth-first search. To display path number *n*, it skips whole groups
of paths ending in the same predecessor, without listing those paths.
Paths are displayed in import order even in the reverse view. The
one-based number depends on the snapshot, starting file and direction.
For a durable citation, use the JSON record with its revision, paths,
line numbers and file digests. Upstream packages stay outside the graph.
The [test](tests/imports.test.mjs) compares the distances and counts
against a separate recurrence over the acyclic module graph.

```sh
python -B -m atlas find "Erdos 934"
python -B -m atlas find "四维立方体"
python -B -m atlas find "ConnectedEdgePartitions.edge_count_mod_compatible" --json
python -B -m atlas changes --json
python -B -m atlas check
```

A successful search exits with 0. No matches returns 1 and an empty JSON
array in JSON mode. A family can match its descriptive text even when no
declaration matches the query literally. Use the full catalogue for bulk work.

| Output | Contract |
| --- | --- |
| `catalog.json` | [JSON Schema, draft 2020-12](catalog.schema.json) with schema version 1. Group and declaration name together identify a result. Source lines are one-based. |
| `formalization.yaml` | An exact copy of the [source registry](../lean/formalization.yaml). Its file digest is `registry_sha256` in the catalogue. |
| `citations.bib` | One minimal BibTeX record per version. Titles and PDF digests come from version records. Credit the original sources listed in the research notes. |
| `modules.json` | For each module, its group, path, source SHA-256, declarations and imports. Each `imports[i]` is a zero-based position in `modules`. The corresponding `import_lines[i]` is a one-based line in the importing file. Use the path as a stable link. |
| `changes.json` | New PDF versions, new or changed Lean files and the declaration records that differ from batch01. A record is keyed by file path and name. Moving a statement removes one record and adds another. |
| `cube-minima.csv` | A row for every hexadecimal target mask. Minimum, number of optimal trace families and minimum with disjoint traces. |
| `overview.html`, `overview.zh.html` | Printable reading guides in English and Chinese. |

For a source-only publication, `documents` is empty. Its `notes` point to
the project README and its groups identify the corresponding Lean sources.
The example below prints the primary subject code and the newest version
of each available document.

```python
import json
from pathlib import Path

catalogue = json.loads(Path("_site/catalog.json").read_text(encoding="utf-8"))
for family in catalogue["families"]:
    for paper in family["documents"]:
        newest = paper["versions"][0]
        print(paper["msc"][0], paper["id"], newest["version"], newest["sha256"])
```

## Evidence and provenance

- [CONTENTS.md](../CONTENTS.md) provides the scope, editorial classifications,
  contribution tags and links. [families.toml](families.toml) adds short reading
  notes in both languages, bibliographic selections and a starting declaration.
- [formalization.yaml](../lean/formalization.yaml) records statements, axiom
  sets and source paths. The Atlas locates a unique matching declaration
  line by its final name component and shows an excerpt. The [Lean workflow](../ci/README.md)
  checks the defining module and the actual axiom set during a replay.
- The research revision is the last Git change to Lean sources, project
  notes, public verification receipts or research documents.
  A separate digest binds the declaration registry,
  so bibliography corrections leave proof links stable. The build rejects
  uncommitted changes to these inputs. A PDF link uses the commit for its current
  bytes. In a shallow clone the snapshot revision is used and the
  historical date is omitted. Use full history for publication.
- With complete Git history, the build reads batch01 directly from Git.
  It checks the [archived payload](../ARCHIVE-SNAPSHOT.json) by object ID,
  file mode, size and digest before comparing the declaration records.
  A new entry can document earlier work. A shallow clone reports the
  unavailable comparison explicitly. Public access and reuse are governed by
  [individual rights and upstream licenses](../NOTICE.md).

See [contributing](../CONTRIBUTING.md) for build checks, editorial updates
and the optional GitHub Pages workflow.

## 中文使用说明

解压完整的 `proof-atlas` 文件夹，打开 `index.zh.html`。若从源码构建，在完整 Git 克隆的根目录运行 `python -B -m atlas build`，随后直接打开 `_site/index.zh.html`。构建需要 Python 3.11 或以上版本和 PyYAML。

- 按 `/` 搜索问题编号、分类号、中文关键词或 Lean 声明。点开研究专题后，可查看精确范围、论文各版本、依赖版本及源码节选。
- 在[研究动态](https://zycxfyh.github.io/math-public/updates.zh.html)中按专题或文件类型筛选，点提交标题可看逐行差异。Atom 订阅保留最近至多 50 次涉及研究材料的非合并提交。
- 在[《第七盏灯》](https://zycxfyh.github.io/math-public/lights.zh.html)里用两种颜色点灯，也能直接[在 GitHub 上解第一题](lights/PLAY.zh-CN.md)。[独立附录](lights/README.md#中文)列出 18 道题的唯一性证明和复算方法。
- 在四维立方体实验中选择“重叠省去一个超平面”，切换“Lean 原始证书”和“最小覆盖”。两种算法逐行核对的结果可导出为 CSV。
- 选择“旋转 3D 模型”，拖动旋转或点击方向按钮。点选节点或编号即可改变顶点集，当前模型可以导出为 STL，按毫米导入。大小和形状区分选中、未选中和重叠的顶点。实物打印前需检查支撑和尺寸。
- 看[两只钟的短片](https://zycxfyh.github.io/math-public/film.zh.html)，从任意章节跳到可操作的走法。试试[钟面侦探](https://zycxfyh.github.io/math-public/detective.zh.html)，再[同时测试 22 种尺寸](https://zycxfyh.github.io/math-public/beyond.zh.html)。用[独立程序](echo/README.md#中文)复算浏览器导出的 JSON。
- 在 Cayley 图实验中切换起始边，观察距它最远的边。在平衡分割实验中切换 621 与 622，观察最优位置的变化。
- 在[六团实验](https://zycxfyh.github.io/math-public/clique.zh.html?five=1&ring=1)中，删去一条假设，检查反例能否连通，导出完整边集。Lean 项目给出的反例由 14 个互不相连的四团组成。55 个顶点的连通例子由网页另行计算。
- 点击“保存图卡”，即可离线生成带有当前参数、研究版本和二维码的 PNG。扫码会打开在线版并恢复同一组参数。若需长期复核，请保留导出的 JSON 和对应提交。
- 选择“Lean”可在本地阅读完整模块、跳转到指定行、浏览直接引用和反向引用。这里展示文件之间的关系，不能据此判断某条定理具体依赖了哪些引理。
- 打开“追踪模块引用”，按步数或声明名选择文件。默认的 `OriginalCover4` 到 `CoverTable` 有 17 条最短路径，均为 4 步。点击行号可核对每条 `import`，也可跳至指定序号、反向查找或导出带有版本和文件摘要的 JSON。
- 论文 PDF、研究模块、检索和实验均可离线使用。GitHub、外部文献及打印版中的固定链接需要联网。网页计算未运行 Lean 内核。复查证明请核对具体提交、证明组及[回放记录](../ci/README.md)。
