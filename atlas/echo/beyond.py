"""One question across 22 sizes, then a counterexample for every fixed limit."""

from html import escape
from pathlib import Path

from ..data import git
from ..view import blob, icon
from . import dials

ROOT = Path(__file__).parent


def install(files):
    for name in ("beyond.js", "beyond.css"):
        files[name] = (ROOT / name).read_text(encoding="utf8")
    files["Horizon.lean.txt"] = (ROOT / "Horizon.lean").read_bytes()


def finite(t, end):
    lengths = "".join(f"<option>{k}</option>" for k in range(1, dials.LIMIT + 1))
    return f"""<section id="sweep" class="bx-desk needs-js" aria-label="{t("Test the same questions at every size", "在所有尺寸上测试相同的问题")}">
<div class="bx-line">
<div class="bx-inputs">
<label>{t("Ask for length", "问几步")} <select id="ask">{lengths}</select></label>
<label>{t("Second length", "第二问")} <select id="second"><option value="0">{t("None", "不加")}</option>{lengths}</select></label>
</div>
<div class="bx-score"><strong id="hits"></strong> <span>{t("sizes solved", "种尺寸认全")}</span></div>
</div>
<div id="dials"></div>
<div class="bx-key"><span><i></i>{t("Distinct answers", "全部分开")}</span>
<span><i></i>{t("Some clocks still match", "还有相同回答")}</span>
<span>{t("Select a dial to inspect it.", "点钟面查看具体走法数。")}</span></div>
<div class="bx-readout" role="status" id="summary"></div>
<div class="bx-line"><div class="bx-actions">
<button id="seven">{t("Try 7", "问 7 步")}</button>
<button id="find">{t("Search from 1", "从 1 步开始找")}</button>
<button id="outlast" class="bx-fill">{t("Beat this test", "让这套问法失效")}{icon("down")}</button>
</div><div class="bx-actions"><button data-copy-panel="sweep">{icon("copy")}{t("Link", "链接")}</button>
<button id="save-sweep">{icon("download")} JSON</button></div></div>
<p class="bx-status" id="sweep-copy" role="status"></p>
</section>
<div class="bx-explain">
<h2>{t("How far do we need to look?", "最少要看到第几步？")}</h2>
<p>{t("A clock has n marks. Choose two different integers from 1 to (n−1)/2 and allow either sign on each jump. Start at 0. Count ordered walks that finish at 0, allowing revisits. Renaming the marks without changing adjacency does not change the type. Disconnected clocks count too.",
"每只钟有 n 格，从 1 到 (n−1)/2 中挑两个不同步长，每步都能正走或反走。从 0 出发，允许折返，按顺序数恰好回到 0 的走法。只差重新编号的图算同一类。这里也包括不连通的钟。")}</p>
<p>{t("Each dial shows the number of different answers over the number of graph types, once the size is known. If two questions are chosen, we compare the ordered pair of answers. The questions stay fixed across all 22 odd sizes from 9 to 51.",
"小钟面上方是格数，下方是能得到的不同回答数与图类总数。格数已知，两问时把两个回答合起来比较。用相同的问题逐个测试 9 至 51 之间的 22 个奇数尺寸。")}</p>
<details><summary>{t("Reveal the shortest test and its lower bound", "揭晓最短问法和它为何不能再短")}{icon("down")}</summary>
<p>{t("Asking for 7 works at 10 of the 22 sizes. Asking for 17 works at all 22. At size 51, the clocks (1,16) and (1,18) agree at every length from 0 through 16. At 17 they give 87,380 and 87,382. Even asking every shorter question cannot distinguish those two.",
"问 7 步能通过 10 种尺寸，问 17 步能通过全部 22 种。在 51 格上，步长 (1,16) 与 (1,18) 的两只钟从 0 步到 16 步全部打平。第 17 步它们分别报 87,380 和 87,382。即使把所有更短的问题全问一遍，也分不开它们。")}</p>
<p>{t("This is a finite computation. Each graph type is represented by a set of jump pairs related by invertible multipliers. A different answer on every representative rules out all other identifications.",
"这是有限枚举的结果。先用与格数互素的乘数重编号，把能互相变换的步长组合并起来。各组代表在某个步数的回返数两两不同，就排除了更多同构的可能。")}</p>
<a href="detective{end}?n=51&amp;k=17#answers">{t("Inspect all 51-mark readings", "逐个查看 51 格的回答")}{icon("arrow")}</a>
</details></div>"""


def horizon(t):
    return f"""<section id="horizon" class="bx-horizon">
<div class="eyebrow">02 <b>/</b> {t("Beyond the sample", "换一对更大的钟")}</div>
<h2>{t("You name the limit. Can the clocks hide longer?", "你定上限，它们能藏多久？")}</h2>
<p>{t("Choose the longest walk you can check. We construct two connected clocks that tie at every length up to your limit and differ later.", "设一个你愿意检查的最大步数。这里会构造两只连通的钟，从第 0 步一直到你设定的上限，回返计数全都相同。再往后看，它们才会露馅。")}</p>
<div class="bx-vernier needs-js">
<div class="bx-line"><label for="limit">{t("Your limit", "你的上限")} <strong id="cap"></strong></label>
<input id="limit" type="range" min="0" max="126" step="1" value="17">
<div class="bx-actions"><button data-cap="6">6</button><button data-cap="17">17</button><button data-cap="100">100</button></div></div>
<p id="rule" role="status"></p>
<div id="timeline" aria-hidden="true"></div>
<div class="bx-ticks"><span>{t("One bar per length, starting at 0", "从 0 步开始，每条代表一个步数")}</span><span id="edge"></span></div>
<div class="bx-stepper">
<button id="earlier" aria-label="{t("Previous length", "上一步")}">{icon("prev")}</button>
<label for="at">{t("Read k", "查看步数")} <b id="focus-length"></b></label>
<input type="range" min="0" max="19" step="1" id="at" value="17">
<button id="later" aria-label="{t("Next length", "下一步")}">{icon("next")}</button>
</div>
<div id="trial" aria-live="polite" aria-atomic="true">
<div class="bx-compare"><span id="jump-a"></span><strong id="read-a"></strong></div>
<div class="bx-compare"><span id="jump-b"></span><strong id="read-b"></strong></div>
<p id="gap"></p></div>
<div class="bx-line"><div class="bx-actions">
<button id="at-limit">{t("At your limit", "回到上限")}</button>
<button id="last-tie">{t("Last tie before the split", "分开前一步")}</button>
<button id="split" class="bx-fill">{t("First difference", "第一次分开")}{icon("next")}</button>
</div><div class="bx-actions"><button data-copy-panel="horizon">{icon("copy")}{t("Link", "链接")}</button>
<button id="save-horizon">{icon("download")} JSON</button></div></div>
<p id="horizon-copy" class="bx-status" role="status"></p>
</div>
</section>"""


def proof(t, end, rev):
    lean = (ROOT / "Horizon.lean").read_text(encoding="utf8")
    def code(name):
        return blob(rev, "atlas/echo/" + name)
    return f"""<section id="proof" class="bx-explain">
<div class="eyebrow">03 <b>/</b> {t("The proof", "为什么总能藏得更久")}</div>
<h2>{t("Where the extra two walks come from", "为什么最后总差两条？")}</h2>
<p>{t("For instance, with a limit of 17, take two clocks with 57 marks. Use jumps ±1, ±18 on A and ±1, ±20 on B. Both have 4,248,512,840 returns at length 18. At 19 the counts are 349,526 and 349,524.", "例如把上限定在 17 步。取两个 57 格的钟，A 走 ±1、±18，B 走 ±1、±20。第 18 步两边都是 4,248,512,840 种，第 19 步才变成 349,526 和 349,524。")}</p>
<h3>{t("1. Pick a larger boundary", "1. 把分界设在上限之外")}</h3>
<p>{t("Given any natural limit L, choose m = 6t + 7 greater than L, with t a nonnegative integer. Use 3m marks and long jumps of m−1 and m+1. Both clocks also allow ±1, so both are connected.",
"给定任意自然数上限 L，取一个大于 L 的 m = 6t + 7，其中 t 为非负整数。两只钟都有 3m 格，长跳分别为 m−1 和 m+1。两边都允许走 ±1，所以两只钟都是连通的。")}</p>
<h3>{t("2. Use the same instructions", "2. 给两只钟同一串指令")}</h3>
<p>{t("At every step choose a sign s = ±1 and a short or long jump. A short jump is s on both clocks. A long jump is s(1−m) on A and s(1+m) on B. This lists each of the four moves once on each clock. Let P add all the signs, R just those on long jumps.",
"每一步选一个符号 s = ±1，再选短跳或长跳。短跳两边都走 s。长跳在 A 上走 s(1−m)，在 B 上走 s(1+m)。这恰好把每只钟的四个选项各列了一次。把所有符号相加得到 P，只加长跳的符号得到 R。")}</p>
<div class="bx-math"><span>A　P − mR</span><span>B　P + mR</span></div>
<p>{t("A return needs a multiple of 3m, so m divides P. Before m steps, |P| is smaller than m. Only P = 0 can work, and then both tests reduce to asking whether 3 divides R.", "回家要求位移是 3m 的倍数，因而 m 必须整除 P。还没走满 m 步时，|P| 小于 m，只能 P = 0。这时两边都只需检查 R 是否被 3 整除。")}</p>
<h3>{t("3. Count the long jumps", "3. 只数长跳出现了几次")}</h3>
<p>{t("At m steps, P can reach +m or −m. Each means all signs agree. For either sign, if j jumps are long, A returns when j leaves remainder 1 modulo 3. B needs remainder 2. Since m is odd, P cannot be zero. Each subset of the m positions can be the long jumps.",
"走到第 m 步时，P 首次能到达 +m 或 −m，此时符号全相同。无论全正还是全负，若长跳有 j 次，A 要求 j 除以 3 余 1，B 要求余 2。m 是奇数，这次 P 不会为零。每选一个位置子集，就得到一种长跳安排。")}</p>
<div class="bx-piles needs-js">
<div class="bx-line"><label for="slots">{t("Positions", "可选位置数")} <b id="slot-count"></b></label><input type="range" min="0" max="19" id="slots" step="1">
<button id="next-slot">{t("Add a position", "加一个位置")}</button></div>
<div class="bx-bins">{''.join(f'<div><span>{t("Remainder", "余数")} {i}</span><strong id="pile-{i}"></strong></div>' for i in range(3))}</div>
<p id="pile-gap" role="status"></p>
<div class="bx-keyline">{t("Positions modulo 6 and the resulting difference. Pick a column to try the first six cases.", "按位置数除以 6 的余数查看差值。点一列，试试前六个例子。")}</div>
<div id="cycle" aria-label="{t("Six-step pattern","六步循环")}" role="group"></div>
<button id="at-boundary">{t("Go to m", "看第 m 步")}</button>
</div>
<p>{t("With zero positions the three counts are (1, 0, 0). Adding a position either keeps the remainder or advances it by one. Thus (a, b, c) becomes (a+c, b+a, c+b). Subtracting consecutive piles cancels the common part. The difference b−c cycles through 0, 1, 1, 0, −1, −1.",
"从零个位置开始，三堆的计数是 (1, 0, 0)。增加一个位置，可以不选它，也可以选它让余数前进一格。所以 (a, b, c) 变成 (a+c, b+a, c+b)。相邻两堆作差会消去共同项。差 b−c 依次经过 0、1、1、0、−1、−1，再循环。")}</p>
<details><summary>{t("Why must the pattern repeat?", "为什么一定循环？")}{icon("down")}</summary>
<p>{t("Let x = b−c and y = a−b. One step sends (x, y) to (x+y, −x). Three steps give (−x, −y), so six restore the initial pair (0, 1).",
"记 x = b−c，y = a−b。递推一步，(x, y) 变为 (x+y, −x)。三步后得到 (−x, −y)，六步后就回到初始的 (0, 1)。")}</p></details>
<p>{t("Since m leaves remainder 1 modulo 6, each sign contributes one extra return on A. Together they give two. Translation makes the counts independent of the start. A graph isomorphism would preserve all return counts, so these graphs are different. This works for every fixed finite list of lengths by taking its maximum as L.",
"m 除以 6 余 1，每个符号方向都让 A 多一条，合起来恰好多两条。平移说明计数与起点无关，图同构必须保留回返数，所以两张图不同构。对任意预先固定的有限步数清单，取其中的最大值为 L 就能这样构造。")}</p>
<p><a href="echo{end}?k=7#compare">{t("With m = 7 we recover the original two clocks.", "取 m = 7，恰好回到最初的两只钟。")}</a></p>
<details id="source"><summary>{t("Check the Lean proof", "核对 Lean 证明")}{icon("down")}</summary>
<p>{t("This independent companion proves the recurrence comparison through the first difference and rules out adjacency-preserving bijections on residues. The slider stops at 126. The theorem has no such limit. The finite survey and the original paper have separate scopes. The page runs integer arithmetic and does not run Lean.",
"独立附录证明了首次分歧前的相等、分歧时的差额，并排除了剩余类上保邻接的双射。网页上限为 126，定理适用于任意自然数上限。上方的有限枚举和原论文各有自己的范围。网页只做整数运算，不运行 Lean。")}</p>
<p><a href="{code("Horizon.lean")}">GitHub · {rev[:7]}</a>　<a href="Horizon.lean.txt" download="Horizon.lean">{t("Save file", "下载文件")}</a></p>
<pre tabindex="0">lean -DwarningAsError=true Horizon.lean</pre>
<pre tabindex="0"><code>{escape(lean)}</code></pre></details>
<details id="agent"><summary>{t("Reproduce this with a local agent", "让本地智能体复核这次实验")}{icon("down")}</summary>
<p>{t("Try this task. Find the shortest question that separates all clocks at each known size. Test it on the 22 sizes. Then beat your own test with two connected clocks. Return the first difference and a verifiable record.",
"试试这项任务。找出能在每个已知尺寸内分开所有钟的最短通用一问。在 22 个尺寸上检验。随后构造两只连通的钟，推翻自己对所有尺寸的猜想。交出首次分歧和可复核记录。")}</p>
<p><a href="{code("mission.py")}">{t("Run a complete example", "跑一遍完整示例")}</a> · {t("A deterministic MCP client tries lengths in order, records all failed sizes, then challenges its own best rule. It requires the local SDK and no model.", "确定性的 MCP 客户端依次尝试步数，保留每次失败的尺寸，再挑战自己的最优问法。需要在本机安装 SDK，无需模型。")}</p>
<pre tabindex="0">python -B atlas/echo/mission.py --save run</pre>
<p>{t("You can also ask a tool-enabled assistant to use the following calls.", "也可以让能调用工具的助手尝试下面的操作。")}</p>
<pre tabindex="0">sweep_clocks(k=17)
outlast_clocks(limit=17)
verify_clocks(receipt=…)</pre>
<p>{t("From a checkout, use Python 3.11+ to check the downloaded JSON. The independent checker counts choices with binomial coefficients. A valid record can describe an unsuccessful strategy.", "在仓库根目录用 Python 3.11 或以上版本复核下载的 JSON。独立程序用二项式系数计数。记录复算通过，也可能忠实地记录了一次失败。")}</p>
<pre tabindex="0">python -B atlas/echo/dials.py verify sweep.json
python -B atlas/echo/dials.py verify horizon.json</pre>
<p><a href="{code("README.md")}">MCP</a>　<a href="{code("dials.py")}">Python</a>　<a href="{code("dials.js")}">JavaScript</a></p>
</details></section>"""


def page(site):
    t, end = site.t, site.end
    rev = git("log", "-1", "--format=%H", "--", "atlas/echo")
    title = t("A perfect score. What breaks it?", "22 次全对，下一次呢？")
    desc = t("Ask the same return-count question on 22 clock sizes. Then build a pair that fools every test up to a limit you choose.",
             "把同一个回返问题问遍 22 种尺寸，再构造一对能骗过整张测试单的钟。")
    body = f"""<div class="subnav"><a href="detective{end}" class="back">{icon("prev")}{t("Clock detective", "钟面侦探")}</a>
<a href="#horizon">{t("Build a counterexample", "直接构造反例")}{icon("down")}</a></div>
<article class="beyond"><div class="bx-intro"><div class="eyebrow">{t("Clock detective", "钟面侦探")} <b>/</b> 03</div>
<h1>{title}</h1>
<p>{t("Pick a walk length. At each size, can the number of ways home tell every clock apart? Try to light up all 22 dials.", "选一个步数。只看走完后回到原点的走法数，能在每种尺寸里认出所有钟吗？试试点亮全部 22 只小钟。")}</p></div>
<noscript><p>{t("The worked example and proof are below. Turn on JavaScript to try other lengths.", "下方有完整例子和证明，启用脚本可更换步数。")}</p></noscript>
{finite(t, end)}{horizon(t)}{proof(t, end, rev)}</article>"""
    return site.page("beyond", title, desc, body, ("dials", "beyond"), active="experiments")
