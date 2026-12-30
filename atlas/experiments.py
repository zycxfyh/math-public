"""Reading prompts, controls and evidence paths for the finite experiments."""

from html import escape as esc

from .data import PAGES
from .view import LABS, anchor, blob, icon, lab_for

PROMPTS = {
    "cayley": ("How far apart can two edges be?", "两条边相距最远能有多远？"),
    "cube": ("Which vertex sets need four planes?", "哪些顶点集需要四个超平面？"),
    "shores": ("Where does the maximum occur?", "最大值出现在哪一侧？"),
    "clique": ("Which condition can you drop?", "哪条条件可以删去？"),
}
EXPLAIN = {
    "clique": (
        "Keep three hypotheses and remove one. Can you still guarantee six mutually adjacent vertices?",
        "保留三个条件，去掉一个。还能保证找到六个两两相邻的顶点吗？",
    ),
    "cayley": (
        "Compare four extremal graphs. Choose an edge to see its distances to every other edge in the line graph.",
        "比较四个极值图。选定一条边，查看它在线图中到其他各边的距离。",
    ),
    "cube": (
        "Select vertices. Compare the stored Lean certificate with the smallest cover when planes may share vertices.",
        "选择顶点，对比 Lean 原始证书与允许超平面覆盖相同顶点时的最小方案。",
    ),
    "shores": (
        "Compare a short list of candidate shores with a separate calculation over every possible shore size.",
        "用一组候选值预测最优划分，再逐一计算所有可能的二分图两侧大小进行核对。",
    ),
}


def experiments(site):
    t, end = site.t, site.end
    title = t("Experiments", "交互实验")
    desc = t(
        "Try a conjecture in your browser, find where it breaks and follow the links to see what Lean proves.",
        "在浏览器里试一个猜想，找出它在哪里失效，再打开源码核对 Lean 证明的范围。",
    )
    body = f"""<div class="family-head"><div class="eyebrow">Proof Atlas <b> / </b> {t("Interactive", "可交互")}</div>
<h1>{title}</h1><p class="dek">{desc}</p>
<p><a href="{t("challenges.pdf", "challenges.zh-CN.pdf")}">{t("Four printable question cards", "打印四张实验题卡")} {icon("download")}</a>
 · {t("A4 PDF, print on both sides and flip on the long edge.", "A4 双面 PDF，沿长边翻页。")}</p>
</div>
{site.showcase_hero()}
<section class="clock-series" aria-labelledby="clock-title">
<div><div class="eyebrow">{t("Graph theory", "图论")} <b>/</b> {t("A story in three questions", "三个问题")}</div>
<h2 id="clock-title">{t("Two clocks, one walk", "两只钟，谁先露馅？")}</h2>
<a class="clock-watch" href="film{end}"><img src="clock-fold.svg" width="1140" height="324" alt="">
<span>{icon("play")}{t("Watch the short film", "看短片")} · 1:36</span></a></div>
<ol><li><a href="echo{end}"><span>01</span>{t("Tied after six steps. What about seven?", "六步打平。第七步呢？")}{icon("arrow")}</a></li>
<li><a href="detective{end}?n=25&amp;k=7#board"><span>02</span>{t("Can a single question identify a clock?", "只问一次，能认出每只钟吗？")}{icon("arrow")}</a></li>
<li><a href="beyond{end}"><span>03</span>{t("Pass all 22 tests. Can you still be wrong?", "22 次全对，还能找出反例吗？")}{icon("arrow")}</a></li></ol>
</section>
<section class="lamp-series" aria-labelledby="lamp-title">
<a href="lights{end}" class="lamp-open" aria-label="{t("Play The Seventh Light", "玩第七盏灯")}"><img src="seventh-light.svg" width="378" height="378" alt=""></a>
<div><div class="eyebrow">{t("Four-cube", "四维立方体")} <b>/</b> {t("18 puzzles", "18 道题")}</div>
<h2 id="lamp-title"><a href="lights{end}">{t("The Seventh Light", "第七盏灯")}</a></h2>
<p>{t("Three corners in one colour light the fourth. Can you make lamp 0 glow in both colours without touching it?", "同色点亮矩形的三个角，第四个角就会自己亮。你能一次也不碰 0 号灯，却让它亮两种颜色吗？")}</p>
<a class="textlink" href="lights{end}">{t("Play on the four-cube", "点亮第一盏灯")}{icon("arrow")}</a></div></section>
<div class="experiments">"""
    for i, lab in enumerate(LABS, 1):
        f = lab_for(site.data, lab)
        body += f'''<article><a href="{lab}{end}">
<img src="mini-{lab}.svg" alt="" width="320" height="220">
<div class="eyebrow">0{i} <b> / </b> {t(*LABS[lab])}</div>
<h2>{t(*PROMPTS[lab])}</h2></a><p>{t(*EXPLAIN[lab])}</p>
<div class="links"><a href="{lab}{end}">{t("Try it", "开始实验")}{icon("arrow")}</a>
<a href="r/{f["id"]}{end}">{t("Research notes", "研究说明")}</a></div></article>'''
    return site.page("experiments", title, desc, body + "</div>", ("catalogue",))


def tools(t):
    return f"""<div class="export"><button id="download" class="btn">{icon("download")}{t("Export JSON", "导出 JSON")}</button>
<button id="share" class="btn">{icon("copy")}{t("Copy link", "复制链接")}</button>
<button class="btn" id="poster" data-base="{PAGES}" aria-describedby="poster-note">{icon("download")}{t("Save PNG", "保存图卡")}</button></div>
<p class="poster-note" id="poster-note">{t("The PNG includes a QR code to reopen these settings online.", "图卡内含二维码，扫码可在线复现当前参数。")}</p>
<p class="poster-note" id="poster-status" role="status"></p>"""


def cayley(site):
    t = site.t
    return f'''<div class="presets" id="examples" role="group" aria-label="{t("Graph", "图")}">
<button>ℤ₂₁ · ±1, ±6</button><button>ℤ₂₁ · ±1, ±8</button>
<button>ℤ₃₈ · ±1, ±7, ±11</button><button>ℤ₃₈ · ±1, ±8, ±12</button></div>
<div class="lab-panel">
<div class="canvas"><svg id="graph" viewBox="0 0 440 440" role="img" aria-label="{
        t("Edge distances in a Cayley graph", "Cayley 图的边距离")
    }"></svg>
<div class="legend" id="legend"></div></div>
<div class="results"><div class="eyebrow">{t("Line graph diameter", "线图直径")}</div>
<div class="reading-number" id="diameter"></div><p id="geometry"></p>
<label for="edge">{t("Starting edge", "起始边")} <output id="edge-name"></output></label>
<input id="edge" type="range" min="0" value="0">
<p class="help">{
        t(
            "Select an edge in the diagram or move the slider. One step takes you to an edge sharing an endpoint.",
            "点选图中的边或移动滑块。走一步可以到达任一条有公共端点的边。",
        )
    }</p>
<div id="edge-summary" class="calculation" aria-live="polite"></div>
<div class="check">{icon("check")}<span id="checked"></span></div>{tools(t)}</div></div>'''


def model_tools(t):
    return f'''<div class="mode display" role="group" aria-label="{t("View", "显示方式")}">
<button id="slices-view" aria-pressed="true">{t("Two slices", "两个切片")}</button>
<button id="model-view" aria-pressed="false">{t("Rotate in 3D", "旋转 3D 模型")}</button></div>
<div id="model-panel" hidden>
<canvas id="solid" width="960" height="840" role="img" aria-describedby="solid-caption"></canvas>
<div class="turn" role="group" aria-label="{t("Rotate the model", "旋转模型")}">
<button data-turn="-15 0" aria-label="{t("Turn left", "向左旋转")}">←</button>
<button data-turn="15 0" aria-label="{t("Turn right", "向右旋转")}">→</button>
<button data-turn="0 -15" aria-label="{t("Turn up", "向上旋转")}">↑</button>
<button data-turn="0 15" aria-label="{t("Turn down", "向下旋转")}">↓</button>
<button id="home-view">{t("Reset view", "复位")}</button></div>
<p id="solid-caption" class="help">{t("Drag to rotate. Select beads or use the numbered buttons. Larger beads mark selected vertices. A box marks overlap.", "拖动旋转，点选模型上的节点或下方编号。大球表示选中的顶点，方块表示重叠。")}</p>
<div class="links"><button class="btn" id="save-solid">{icon("download")}{t("Export STL", "导出 STL")}</button>
<a href="#projection">{t("How to read it", "模型说明")}{icon("arrow")}</a></div>
<p id="solid-info" class="help" role="status"></p></div>'''


def cube(site):
    t = site.t
    diagrams = ""
    for half in [0, 1]:
        points = [
            (17 + 48 * (i & 1) + 18 * ((i >> 1) & 1), 36 + 48 * ((i >> 2) & 1) - 19 * ((i >> 1) & 1))
            for i in range(8)
        ]
        lines = ""
        buttons = ""
        for i, (x, y) in enumerate(points):
            for j in (1, 2, 4):
                if i & j:
                    a, b = points[i ^ j]
                    lines += f'<path d="M{x} {y} L{a} {b}"/>'
            v = i + 8 * half
            coord = ", ".join(str((v >> k) & 1) for k in range(4))
            buttons += f'''<button data-v="{v}" aria-label="{t("Vertex", "顶点")} {v} ({coord})"
 title="({coord})" style="left:{x}%;top:{y}%">{v}</button>'''
        diagrams += f"""<div class="slice"><div><svg aria-hidden="true" viewBox="0 0 100 100">{lines}</svg>
{buttons}</div><p>x₄ = {half}</p></div>"""
    return f'''<div class="presets" id="examples" role="group" aria-label="{t("Vertex sets", "顶点集")}">
<button data-mask="fffe">{t("One missing", "只缺一点")}</button>
<button data-mask="0357">{t("Overlap saves a plane", "重叠省去一个超平面")}</button>
<button data-mask="6996">{t("Odd parity", "奇校验")}</button>
<button data-mask="00ff">{t("One face", "一个立方体面")}</button>
<button data-mask="ffff">{t("Full", "全集")}</button><button data-mask="0000">{t("Empty", "空集")}</button>
<button id="random">{t("Random set", "随机集合")}</button></div>
<div class="lab-panel"><div class="canvas cube-display">
{model_tools(t)}<div id="vertex-tools"><div class="cube-slices">{diagrams}</div>
<div class="mask"><span id="selected"></span><label for="mask">{t("Hex mask", "十六进制掩码")}</label>
<input id="mask" type="text" maxlength="4" size="4" pattern="[0-9A-Fa-f]{{1,4}}" spellcheck="false" autocomplete="off"></div>
<p id="vertex" class="help">{t("Vertex i uses the four bits of i, starting with the low bit.", "顶点 i 的坐标从 i 的最低位起依次读取。")}</p></div></div>
<div class="results">
<div class="mode" role="group" aria-label="{t("Show a cover", "选择覆盖方案")}">
<button id="original">{t("Lean certificate", "Lean 原始证书")}</button>
<button id="optimum">{t("Computed minimum", "最小覆盖")}</button></div>
<div id="planes" class="reading-number" aria-live="polite"></div>
<div id="equations"></div>
<p class="help" id="bound"></p>
<p id="families" class="help"></p><div class="check">{icon("check")}<span id="checked"></span></div>
<div class="row-link">{t("Original row", "原始记录")} · <a id="row" href="{blob(site.ref, "lean/p064-exact-cover4/CoverTable.lean")}"></a>
<a id="local-row" href="reader{site.end}">{t("Read locally", "本地阅读")}</a></div>
{tools(t)}</div></div>
<details id="projection"><summary>{t("From four coordinates to a 3D model", "如何把四个坐标画成三维模型")}{icon("down")}</summary>
<p>{t("The outer cube contains vertices 0–7. The inner cube contains vertices 8–15. Each rod joins vertices that differ in exactly one bit. This Schlegel diagram preserves adjacency. Lengths, angles and the original hyperplane equations must be interpreted in four dimensions.", "外层是顶点 0–7，内层是顶点 8–15。每根连杆连接二进制编号恰好相差一位的两个顶点。这张施莱格尔图保留邻接关系。长度、角度和超平面方程仍需在原来的四维空间中理解。")}</p>
<p>{t("Export the current state as a monochrome binary STL. Use millimetres. The mesh has one connected shell. Check supports, scale and clearances in a slicer before printing. No physical print has been tested.", "当前状态可导出为单色二进制 STL。请按毫米导入。模型外壳连通，打印前需在切片软件里检查支撑、比例和间隙。尚未实物试打。")}</p>
<div class="links"><a href="cube{site.end}?mask=0357&amp;mode=minimum&amp;view=3d">{t("Load the 0357 example", "载入 0357 示例")}</a>
<a href="cube-0357.stl" download>{t("Download the 0357 model", "下载 0357 模型")}</a></div></details>
<section class="census"><div>
<div class="eyebrow">{t("Supplemental computation", "补充计算")}</div>
<h2>{t("When does overlap help?", "哪些集合能少用一个超平面？")}</h2>
<p id="savings"></p>
<div class="links"><button id="another" class="btn">{t("Try another example", "再试一个例子")}{icon("next")}</button>
<a href="cube-minima.csv" download>{icon("download")} {t("All minima · CSV", "全部最小值 · CSV")}</a></div>
</div><div class="distribution"><div><span>{t("Min. planes", "最少超平面数")}</span><span>{t("Vertex sets", "顶点集数")}</span></div>
<ol id="histogram" start="0"></ol>
<p class="help">{t("Counts allow overlap. Each set is counted once. The marker follows your selection.", "允许重叠，每个集合只计一次。标记指向当前选择所属的行。")}</p></div></section>
<div class="audit"><button id="audit" class="btn">{t("Check all 65,536 covers", "检查全部 65,536 组覆盖")}</button>
<span id="audit-result" role="status"></span></div>'''


def shores(site):
    t = site.t
    selects = ""
    for key, en, cn, lo, hi in [
        ("k", "Parts", "分组数", 3, 8),
        ("m", "Vertices per part", "每组顶点数", 2, 48),
        ("p", "Integer exponent", "整数指数", 1, 8),
    ]:
        opts = "".join(f"<option>{i}</option>" for i in range(lo, hi + 1))
        selects += f'<label>{t(en, cn)} <i>{key}</i><select id="{key}">{opts}</select></label>'
    return f'''<div class="presets" id="examples" role="group" aria-label="{t("Examples", "示例")}">
<button data-case="4,6,1">{t("Four tied shores", "四个并列最优值")}</button>
<button data-case="5,12,4">{t("Five parts", "五组")}</button>
<button data-case="3,621,3">m = 621 · {t("Off-centre", "偏离中心")}</button>
<button data-case="3,622,3">m = 622 · {t("Centre", "中心")}</button></div>
<div class="lab-panel"><div class="canvas">
<div class="param">{selects}</div>
<svg id="plot" viewBox="0 0 640 310" role="img" aria-label="{
        t("Minimum powered score by shore size", "一侧顶点数变化时的最小幂和")
    }"></svg>
<div class="legend"><span><i class="dot peak"></i>{t("Maximizer", "极大值点")}</span>
<span><i class="dot candidate"></i>{t("Candidate", "候选点")}</span><span><i class="dot cursor"></i>{
        t("Selected", "当前点")
    }</span></div>
<label for="shore">{t("Shore size a", "一侧顶点数 a")} <output id="shore-val"></output></label>
<input type="range" min="0" id="shore"></div>
<div class="results"><div class="eyebrow">{t("Maximum of minimum scores", "最小幂和的最大值")}</div>
<div id="maximum" class="reading-number"></div><p id="winners"></p>
<div id="quota" class="calculation" aria-live="polite"></div>
<div id="candidate-list"></div>
<div class="check">{icon("check")}<span id="checked"></span></div>{tools(t)}</div></div>
<p class="help">{
        t(
            "The two large examples use k = p = 3. Use the smaller sizes to vary k or p. Exact integer scores determine every tie. The plot rescales them for display.",
            "两个大规模示例固定 k = p = 3。调节 k 或 p 时可使用较小规模。所有并列都用精确整数判定，仅绘图时缩放。",
        )
    }</p>'''


def clique(site):
    t, end = site.t, site.end
    f = lab_for(site.data, "clique")
    check = next(d for d in f["declarations"] if d["name"] == "P074.two_triangle_guard_essential")
    labels = [
        ("triangles", "No induced 2K₃", "无诱导 2K₃"),
        ("claw", "No induced claw", "无诱导爪"),
        ("degree", "Minimum degree ≥ 3", "最小度 ≥ 3"),
        ("order", "At least 55 vertices", "至少 55 个顶点"),
        ("none", "Keep all four", "全部保留"),
    ]
    buttons = "".join(f'<button data-drop="{k}">{t(en, zh)}</button>' for k, en, zh in labels)
    return f'''<div class="presets" id="omit" role="group" aria-label="{t("Drop a hypothesis", "删去一条条件")}">
<strong>{t("Drop", "删去")}</strong>{buttons}</div>
<div class="lab-panel clique-panel">
<div class="canvas">
<svg id="witness" role="img" aria-label="{t("Graph witness", "示例图")}" viewBox="-219 -219 438 438"></svg>
<p id="caption"></p>
<div id="construct">
<label><input id="ring" type="checkbox">{t("Join the blocks in a ring", "将各组连成环")}</label>
<label><input id="five" type="checkbox">{t("Exactly 55 vertices", "恰好 55 个顶点")}</label>
</div></div>
<div class="results">
<div class="eyebrow">{t("From the edge list", "根据边表重算")}</div>
<div aria-live="polite" aria-atomic="true"><h2 id="verdict"></h2>
<p id="graph-facts"></p></div><div class="calculation" id="checks"></div>
<p id="why"></p><p class="help" id="witness-detail"></p>
{tools(t)}</div></div>
<div class="clique-note">
<p id="qualification"></p>
<a class="mono-link" href="reader{end}?file={check["file"]}#L{check["line"]}">{check["name"]}{icon("arrow")}</a></div>'''


def lab_page(site, lab):
    t, end = site.t, site.end
    f = lab_for(site.data, lab)
    lead = next(d for d in f["declarations"] if d["name"] == f["lead"])
    title, desc = t(*PROMPTS[lab]), t(*EXPLAIN[lab])
    controls = {"cayley": cayley, "cube": cube, "shores": shores, "clique": clique}[lab](site)
    explanation = {
        "clique": t(
            "A claw has three pairwise nonadjacent leaves at one center. An induced 2K₃ is two disjoint triangles with no edge between them. With all four conditions, the Lean theorem guarantees a six-clique. The four counterexamples show what can happen if one condition is removed.",
            "爪由一个中心和三个互不相邻的叶子组成。诱导 2K₃ 是两个顶点互不相交、彼此之间没有边的三角形。四个条件同时成立时，Lean 定理保证存在六点团。逐个去掉条件，就能看到各自的反例。",
        ),
        "cayley": t(
            "Vertices are residues modulo 21 or 38. Connect residues whose difference is a listed step or its negative. A breadth-first traversal from every edge computes the line diameter. The two degree-four examples have different counts of closed walks of length seven from zero. Bipartiteness separates the degree-six pair.",
            "顶点是模 21 或模 38 的剩余类，差为所列步长或其相反数的两点连边。从每条边出发在线图中进行广度优先遍历，得到线图直径。两个四正则图从零点出发长度为 7 的闭游走数不同。两个六正则图则可用二分性区分。",
        ),
        "cube": t(
            "Choose S inside {0, 1}⁴. Each displayed plane is tested on all 16 vertices. The union must equal S exactly. The browser reconstructs the stored rows from 536 integer planes. In the missing-vertex case, the lower bound for all real hyperplanes comes from a separate alternating-difference proof.",
            "选取 {0, 1}⁴ 的一个子集 S。每个超平面都要在 16 个顶点上检查，交点并集必须恰为 S。浏览器从 536 个整系数超平面还原记录。只缺一个顶点时，对任意实超平面成立的下界来自另一条交错差分证明。",
        ),
        "shores": t(
            "Split the complete bipartite graph with shores a and km − a into k equal parts of size m. If part i takes xᵢ vertices from the first shore, it contains xᵢ(m − xᵢ) edges. Minimize the sum of the p-th powers of these edge counts at fixed a, then maximize over a. The chart shows the powered score before taking a p-th root.",
            "把两侧分别为 a 和 km − a 的完全二分图分成 k 组，每组 m 个顶点。第 i 组若从第一侧取 xᵢ 个顶点，组内就有 xᵢ(m − xᵢ) 条边。固定 a，最小化各组边数的 p 次幂之和，再对 a 取最大。图中显示开 p 次方根之前的幂和。",
        ),
    }[lab]
    caution = {
        "clique": t(
            "For a connected example, delete one edge in each complete block, then join the right endpoint to the next block’s left endpoint cyclically. Every vertex keeps its degree. A port has at most one neighbor outside and its other neighbors form a clique. A non-port sees a clique missing just one edge. Neither can be the center of a claw. No triangle spans two blocks, so every clique of size at least three stays inside a block of at most five vertices. This does not establish a sharp threshold.",
            "要得到连通的例子，从每个完全图中删去一条边，再把右端点与下一组的左端点首尾相连。每个顶点的度数保持不变。端点在组外只有一个邻点，其余邻点构成团。非端点的邻域只缺一条边。两类顶点都不能成为爪的中心。跨组边不在任何三角形中，所以至少三点的团只能位于一个组内，最多有五个顶点。这并未证明 55 是最优阈值。",
        ),
        "cayley": t(
            "Testing four examples shows attainment. The family-wide upper bound and classification require the proof.",
            "检查四个例子能说明界可达到。对整个图族的上界与分类仍需查看证明。",
        ),
        "cube": t(
            "The Lean rows supply disjoint witnesses. The minimum tab separately enumerates the affine spans of at most four independent vertices and checks that their nonempty traces coincide with all 536 patterns. Subset inclusion–exclusion counts unordered families of distinct traces with exactly the selected union. Different equations with the same trace count once. The CSV uses determinants and a separate shortest-path calculation. This census has no Lean verification claim.",
            "Lean 记录给出没有顶点被重复覆盖的方案。“最小覆盖”选项另行枚举至多四个仿射无关顶点的仿射包，核对所有非空交集恰为这 536 种。再用子集容斥，统计并集恰好等于目标的覆盖方案。不同方程截出相同顶点集时只计一种。CSV 由独立的行列式和最短路算法生成。这项补充统计未经 Lean 验证。",
        ),
        "shores": t(
            "The candidate calculation bisects the one-exception row scores. An independent dynamic program tests all quota splits using BigInt arithmetic. The theorem also covers real p ≥ 1. This experiment only computes integer powers.",
            "候选算法对单例外行得分做二分查找。独立动态规划用 BigInt 整数运算检查全部配额划分。定理还适用于实数 p ≥ 1，实验只计算整数次幂。",
        ),
    }[lab]
    sources = {
        "clique": [("lean/p074-claw-seed-bound/P074BoundaryAudit.lean", t("Original graph", "原始构造"))],
        "cayley": [("lean/erdos934-abelian/proof/AbelianSixMainCandidate.lean", t("Degree six", "度数为 6"))],
        "cube": [
            ("lean/p064-exact-cover4/CoverTable.lean", "CoverTable.lean"),
            ("lean/p064-exact-cover4/RealLower.lean", "RealLower.lean"),
        ],
        "shores": [
            ("lean/p065-bipartite-profile/ALL-EXPONENT-ARGMAX-SCOPE.md", t("Crossing rule", "候选点规则")),
            ("lean/p065-bipartite-profile/IndependentRowArgmaxAudit.lean", t("Integer check", "整数核验")),
        ],
    }[lab]
    links = "".join(site.resource(path, name) for path, name in sources)
    if f["documents"]:
        links = f'<a href="{f["documents"][0]["versions"][0]["pdf"]}">{icon("pdf")}PDF</a>' + links
    if lab == "cube":
        trail = (
            f"reader{end}?file={lead['file']}&amp;to=lean/p064-exact-cover4/CoverTable.lean#L{lead['line']}"
        )
        links += f'<a href="{trail}">{t("Trace imports to the plane table", "从定理追踪到超平面表")}{icon("arrow")}</a>'
    story = ""
    if lab == "cube":
        story = f'<p><a class="textlink" href="lights{end}">{t("Play The Seventh Light", "玩一局「第七盏灯」")}{icon("arrow")}</a></p>'
    if lab == "cayley":
        story = f'<p><a class="textlink" href="echo{end}">{t("Try the two clocks puzzle", "玩一局「两只钟，谁先露馅？」")}{icon("arrow")}</a></p>'
    body = f'''<div class="subnav"><a href="experiments{end}" class="back">{icon("prev")}{t("Experiments", "交互实验")}</a>
<a href="r/{f["id"]}{end}">{t("Research family", "研究专题")}{icon("arrow")}</a></div>
<div class="lab-head"><div class="eyebrow">{f["msc"][0][0]} <b> / </b> {t(*LABS[lab])}</div>
<h1>{title}</h1><p class="dek">{desc}</p>{story}</div>
<noscript>{t("Enable JavaScript to run the experiment. The explanation and proof links below work without it.", "运行实验需要启用 JavaScript。下方说明和证明链接无需脚本。")}</noscript>
<p id="failure" role="alert" hidden></p><div id="experiment" class="needs-js">{controls}</div>
<div class="explanation"><div><h2>{t("How it works", "计算方法")}</h2><p>{explanation}</p><p>{caution}</p></div>
<div><h2>{t("Read the proof", "查阅证明")}</h2>
<p>{site.text(f, "limit")}</p>
<a class="mono-link" href="r/{f["id"]}{end}#{anchor(lead)}">{esc(lead["name"])}</a>
<div class="links">
<a href="reader{end}?file={lead["file"]}#L{lead["line"]}">{t("Read locally", "本地阅读")}{icon("arrow")}</a>
<a href="{blob(site.ref, lead["file"], lead["line"])}">Lean · L{lead["line"]}{icon("out")}</a>{links}</div></div></div>'''
    scripts = (
        ("math", "cube-data", "covers", "solid", "cube-parts", "solid-view", "labs")
        if lab == "cube"
        else ("math", "labs")
    )
    if lab == "clique":
        scripts = ("clique", "labs")
    scripts = (*scripts[:-1], "vendor/qrcode", "posters", "labs")
    return site.page(lab, title, desc, body, scripts, active="experiments")
