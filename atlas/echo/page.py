"""Accessible, bilingual text and a printable fallback for the clock exhibit."""

from html import escape
from pathlib import Path

from ..data import git
from ..view import blob, icon
from .check import observation

ROOT = Path(__file__).parent


def install(files):
    for name in ("engine.js", "fold.js", "show.js", "echo.css"):
        files["echo-" + name if name != "echo.css" else name] = (ROOT / name).read_text(encoding="utf8")
    files["TwoClocks.lean.txt"] = (ROOT / "TwoClocks.lean").read_bytes()


def table(t):
    rows = ""
    for k in range(15):
        d = observation(k)
        rows += f'<tr><th scope="row">{k}</th><td>{d["a"]}</td><td>{d["b"]}</td><td>{d["gap"]}</td></tr>'
    return f"""<div class="ec-tab" tabindex="0" role="region" aria-label="{t("Counts", "逐步计数")}"><table><caption>{t("Exact return counts from 0", "从 0 出发，恰好走 k 步的回返数")}</caption>
<thead><tr><th scope="col">k</th><th scope="col">A</th><th scope="col">B</th><th scope="col">A − B</th></tr></thead>
<tbody>{rows}</tbody></table></div>"""


def page(site):
    t, end = site.t, site.end
    title = t("Two clocks, one walk", "两只钟，谁先露馅？")
    desc = t(
        "Each clock has 21 marks. Both have 440 ways home in six steps. Bet on the seventh, then find the reversal.",
        "每只钟有 21 格。走六步，两边都恰好有 440 种走法回到原点。猜猜第七步，再找出谁会反超。",
    )
    file = "lean/erdos934-abelian/proof/AbelianFourWinnerCandidate.lean"
    src = (ROOT / "TwoClocks.lean").read_text(encoding="utf8")
    options = "".join(f'<option value="{v}">{v}</option>' for v in range(28))

    def face(letter, jump):
        return f"""<div class="ec-face ec-{letter}">
<div class="ec-name"><b>{letter}</b> <span>±1 &nbsp; ±{jump}</span></div>
<svg viewBox="0 0 288 288" role="img" id="face-{letter}" aria-label="{t(f'Clock {letter}, steps of 1 or {jump} in either direction', f'{letter} 钟可前后走 1 格或 {jump} 格')}"></svg>
<strong id="returns-{letter}">440</strong><small>{t("return walks", "种走法回到 0")}</small></div>"""

    body = f"""<div class="subnav"><a href="cayley{end}" class="back">{icon("prev")}{t("Cayley graphs", "Cayley 图")}</a>
<a href="film{end}">{t("Watch in 96 seconds", "看 96 秒短片")}{icon("next")}</a>
<a href="#proof">{t("Jump to proof", "直达证明")}{icon("down")}</a></div>
<article class="echo">
<div class="ec-intro"><div class="eyebrow">{t("A puzzle in three acts", "三幕数学实验")} <b> / </b> ℤ / 21ℤ</div>
<h1>{title}</h1>
<p>{t("Start at 0 on a dial with 21 marks. On A, move 1 or 6 ticks in either direction. On B, move 1 or 8. You can revisit any mark. How many ordered walks finish back at 0?", "从 21 格钟面的 0 出发。A 钟每步前后走 1 格或 6 格，B 钟前后走 1 格或 8 格。允许走回头路，次序不同就分开数。有多少种走法能回到 0？")}</p></div>
<noscript><p>{desc} {t("The full table and proof are below. Enable JavaScript to play.", "下方有完整计数表和证明。启用脚本可动手操作。")}</p></noscript>
<p role="alert" id="ec-error" hidden></p>
<section class="ec-stage needs-js" id="compare" aria-label="{t("Compare the clocks", "比较两只钟")}">
<div class="ec-faces">{face("A",6)}
<div class="ec-center"><span id="k-label"></span><b id="relation">=</b><span id="margin"></span></div>
{face("B",8)}</div>
<div class="ec-controls">
<button type="button" id="prev-k" aria-label="{t("One step back", "少走一步")}">{icon("prev")}</button>
<label for="length">{t("Steps", "步数")} <b id="steps">6</b></label>
<input type="range" id="length" min="0" max="28" step="1" value="6">
<button type="button" id="next-k" aria-label="{t("One more step", "多走一步")}">{icon("next")}</button></div>
<div class="ec-answer" aria-live="polite" aria-atomic="true" id="answer"></div>
<div class="ec-vote" id="vote">
<span id="predict"></span><div class="ec-row">
<button type="button" data-pick="A">{t("More on A", "A 更多")}</button>
<button type="button" data-pick="tie">{t("A tie", "一样多")}</button>
<button type="button" data-pick="B">{t("More on B", "B 更多")}</button>
</div></div>
<div class="ec-row ec-jumps"><span>{t("Try", "试一试")}</span>
<button data-k="6">6</button><button data-k="7">7</button><button data-k="8">8</button>
<button data-k="12">12</button><button data-k="14">14</button><button data-k="21">21</button>
<button type="button" id="listen" aria-pressed="false">{t("♪ Listen to steps 1–16", "♪ 听前 16 步")}</button></div>
<div id="score" hidden><div id="notes"></div>
<p>{t("Rising notes mean A leads. Falling notes mean B leads. Two identical notes mean a tie. Pitch does not encode the size of the gap.", "上行表示 A 多，下行表示 B 多，同音表示平局。音高不表示差额大小。")}</p>
<p id="sound-status" role="status"></p></div>
<p class="ec-note" id="total"></p>
<div class="ec-shortcuts"><a href="#tapes">{t("Edit a walk", "改一条路线")}</a>
<a href="#fold">{t("Fold two paths together", "动手翻折")}</a>
<a href="#challenge">{t("Challenge a rule", "给猜想找反例")}</a></div>
</section>
<details class="ec-details"><summary>{t("Check every count through step 14", "核对前 14 步的每一项计数")}{icon("down")}</summary>
{table(t)}<p>{t("Begin with a single empty walk at 0. At each step, every mark sends its whole count to each of its four neighbours. Read the new count at mark 0. These are vertex walks, not distances in the line graph.", "第 0 步只有一条空走法。每一步，每一格把自己的计数分别送给四个邻居。把到达同一格的数加起来，读取 0 格。这次数的是顶点上的闭游走，与原题的线图距离有别。")}</p></details>
<section class="ec-act" id="tapes">
<div class="eyebrow">02 <b> / </b> {t("Change the coordinates", "换个画法")}</div>
<h2>{t("Two signs make one jump", "两枚硬币，决定一步")}</h2>
<p>{t("Toss two coins per step. Use + for heads and − for tails. On each clock the four pairs name its four choices exactly once. The same pair can send the clocks in different directions.", "每一步各抛两枚硬币，正面记 +，反面记 −。四种组合刚好对应每只钟的四种走法。看最后一列，两只钟有时会往相反方向走。")}</p>
<div class="ec-key">{''.join(f'<span><b>{pair}</b><span class="ec-A">A {a}</span><span class="ec-B">B {b}</span></span>' for pair,a,b in (("++","+1","+1"),("−−","−1","−1"),("+−","−6","+8"),("−+","+6","−8")))}</div>
<div class="ec-play needs-js">
<div class="ec-row"><strong id="tape-heading"></strong>
<button data-demo="7">{t("Try 7", "看 7 步")}</button>
<button data-demo="14">{t("Try 14", "看 14 步")}</button>
<button id="rewind">{t("Restore signs", "还原符号")}</button></div>
<div id="bands"></div>
<div class="ec-paths"><div class="ec-A"><svg id="walk-A" viewBox="0 0 288 288" role="img"></svg><strong id="end-A"></strong></div>
<div class="ec-B"><svg id="walk-B" viewBox="0 0 288 288" role="img"></svg><strong id="end-B"></strong></div></div>
<div class="ec-row"><button id="play-route" aria-pressed="false">{t("Play this walk", "播放这条路线")}</button>
<label for="cursor">{t("Frame", "逐步看")} <b id="frame"></b></label><input id="cursor" type="range" min="0" max="6" value="6"></div>
<div id="endpoints" role="status"></div>
<p class="ec-note">{t("This panel follows a single walk. Above, every possible walk is counted, so the totals stay fixed when you flip a sign.", "这里追踪的是一条路线。上面的钟面数了全部走法，翻转符号不会改动总数。")}</p>
<details><summary>{t("All positions in order", "逐步查看两条路线")}{icon("down")}</summary><div id="routes"></div></details></div>
<p>{t("Now add the signs in each row. Call the totals P and Q. One row ending at 7 could be seven pluses. Its order no longer matters to the final position, but every ordering still counts as a walk.", "把上下两行的正负号分别相加，得到 P 和 Q。比如七个加号让 P 等于 7。调换列的顺序不改变终点，但不同的走法仍要分别计数。")}</p>
<div class="ec-gates"><div><b class="ec-A">A</b> P ≡ 0 (mod 7) <span>{t("and", "且")}</span> Q ≡ −P (mod 3)</div>
<div><b class="ec-B">B</b> P ≡ 0 (mod 7) <span>{t("and", "且")}</span> Q ≡ 0 (mod 3)</div></div>
<details class="ec-details"><summary>{t("Why do these tests work?", "为什么可以这样判定回返？")}{icon("down")}</summary>
<p>{t("Read the four columns of the key. Twice the displacement is −5P + 7Q on A and 9P − 7Q on B. Both expressions are 2P modulo 7. Modulo 3 they are P + Q and −Q. A position returns to 0 modulo 21 exactly when both the tests modulo 7 and 3 pass. Doubling makes no difference because 2 and 21 are coprime.", "按上表逐列验算。位移的两倍在 A 上为 −5P + 7Q，在 B 上为 9P − 7Q。模 7 看，两式都等于 2P。模 3 看，分别等于 P + Q 和 −Q。3 与 7 互素，通过两关恰好等价于位移是 21 的倍数。2 与 21 互素，所以把位移翻倍不改变这个判断。")}</p></details>
<div class="ec-math needs-js"><h3 id="bucket-title"></h3>
<p>{t("Group all possible second rows by their remainder modulo 3. Only the target remainder changes between the clocks.", "把所有可能的第二行按 Q 除以 3 的余数分成三堆。两只钟的区别只在于要从哪堆里取。")}</p>
<div id="buckets"></div>
<div id="fibres" class="ec-tab" tabindex="0" role="region" aria-label="{t("Row counts", "分组计数")}"></div><p id="explain"></p></div>
</section>"""
    body += mirror(t)
    body += ending(t, site, src, options, file)
    return site.page("echo", title, desc, body, ("echo-engine", "echo-fold", "echo-show"), active="experiments")


def mirror(t):
    return f"""
<section class="ec-act" id="fold">
<div class="eyebrow">{t("Visual proof", "图解")} <b> / </b> {t("Pair the walks", "给走法配对")}</div>
<h2>{t("Pair 84 walks from each clock", "翻一下，找出 84 对走法")}</h2>
<p>{t("Take seven steps with P = +7. All signs in the first row are +. Plot the running total of the second row, going up for + and down for −. A wants the final height to have remainder 2 modulo 3. B wants 0. Can we match them?", "先看 7 步，固定 P = +7，第一行全是加号。把第二行的累计和画出来，加号上升，减号下降。终点除以 3 余 2 时 A 回家，余 0 时 B 回家。能把它们配成对吗？")}</p>
<div class="ec-fold needs-js">
<div class="ec-row">
<label>{t("Fix", "固定")} P <select id="choose-p"><option value="7">+7</option><option value="-7">−7</option><option value="14">+14</option><option value="-14">−14</option></select></label>
<button id="pair-prev" aria-label="{t("Previous row","上一行")}">{icon("prev")}</button>
<label for="pair-number" id="pair-label"></label>
<button id="pair-next" aria-label="{t("Next row","下一行")}">{icon("next")}</button>
<button id="last-pair">{t("Find the leftover", "找落单的那条")}</button></div>
<input type="range" id="pair-number" min="1" max="43" value="22">
<p id="fold-rule"></p>
<svg id="mirror" viewBox="0 0 680 316" role="img"></svg>
<div class="ec-row" id="hinge">
<button id="bend" class="ec-primary">{t("Reflect tail", "把后半段翻过去")}</button>
<label for="angle">{t("Fold", "翻折")} <span id="angle-label"></span></label><input id="angle" type="range" min="0" max="180" value="0">
</div>
<div class="ec-words"><button id="fold-first"></button><button id="fold-second"></button></div>
<p class="ec-note">{t("Right is time, up is the running total of Q. Select a sign string to replay it on both clocks. Only the two ends of the fold represent walks.", "横轴是步数，纵轴是 Q 的累计和。点一行符号可送回钟面重放。翻折中间的画面只展示动作，两端才是实际走法。")}</p>
<p id="paired" role="status"></p>
</div>
<details class="ec-details"><summary>{t("Why exactly one leftover per side?", "为什么每边只剩一条？")}{icon("down")}</summary>
<p>{t("Mark the third remainder, the one neither clock accepts. For P = +7 it is 1. The first encounter is at height 1 or −2. Reflect all later heights y to 2h − y about that first height h. It swaps remainders 0 and 2 and reverses the later signs. The first encounter stays put, so folding again is the inverse.", "标出两只钟都不接受的第三种余数。P = +7 时它是 1，第一次碰到这样的高度，只可能在 1 或 −2。以第一次碰到的高度 h 为轴，把此后的高度 y 换成 2h − y，恰好交换余数 0 和 2，也就是把后续符号全部反过来。第一次触线不变，再翻一次就能还原。")}</p>
<p>{t("Avoiding both lines forces a zigzag between 0 and −1. It ends on A’s side. P = −7 is its mirror. That leaves two extra returns on A. At 14 steps, the P = 0 walks cancel in full. For P = ±14 the unique zigzags now have even length and end on B’s side.", "若一直避开两条线，就只能在 0 和 −1 间来回，最后落在 A 这边。P = −7 的情形上下对称，合计 A 多两种。到 14 步，P = 0 的走法两边完全相同，P = ±14 时仅剩的折线都走了偶数步，落在 B 这边。")}</p></details>
</section>"""


def ending(t, site, src, options, file):
    end = site.end
    # The manuscript revision can predate this standalone exhibit.
    ref = git("log", "-1", "--format=%H", "--", "atlas/echo")
    if not ref:
        raise ValueError("Commit the clock companion before generating proof links")

    def link(path, name):
        return f'<a href="{blob(ref, "atlas/echo/" + path)}">{name}{icon("out")}</a>'

    return f"""
<section class="ec-act" id="challenge">
<div class="eyebrow">03 <b> / </b> {t("Challenge a rule", "给猜想找反例")}</div>
<h2>{t("Do all even steps tie?", "偶数步总是平局吗？")}</h2>
<p>{t("It works at 2, 4, 6, 8, 10 and 12. Write a rule. Ask for the first exception, or find out why no exception can occur.", "2、4、6、8、10、12 步全部打平。写下一条你相信的规律，看看最早在哪一步出错，或者为什么它永远成立。")}</p>
<form class="ec-claim needs-js" id="claim">
<div class="ec-row"><label>{t("From step", "从第")} <select id="start">{options}</select>{t(" on,", " 步起，")}</label>
<label><span class="sr">{t("Which lengths", "步数范围")}</span><select id="kind">
<option value="all">{t("at every step", "所有步数")}</option><option value="odd">{t("at odd steps", "奇数步")}</option><option value="even" selected>{t("at even steps", "偶数步")}</option></select></label>
<label><span class="sr">{t("Prediction", "猜想")}</span><select id="claim-rule">
<option value="A">{t("A leads", "A 更多")}</option><option value="B">{t("B leads", "B 更多")}</option>
<option value="tie" selected>{t("A and B tie", "都平局")}</option>
<option value="notB">{t("A never trails", "A 不少于 B")}</option><option value="notA">{t("B never trails", "B 不少于 A")}</option></select></label>
<button class="ec-primary" type="submit">{t("Test it", "检验猜想")}</button></div>
<div id="verdict" role="status"></div><button type="button" id="see-witness" hidden>{t("Show the first exception on the clocks", "回到钟面看反例")}{icon("arrow")}</button>
<p class="ec-note">{t("A and B count returns at the same step. The rule includes its starting step if it has the right parity. The proof below covers every later step.", "A 和 B 比的是同一步数下的回返数。若起始步数符合奇偶条件，也计入检验。下方证明覆盖再往后的任意步数。")}</p></form>
<div class="ec-row needs-js"><button id="download">{icon("download")}{t("Save this record", "下载实验记录")} · JSON</button><button id="share">{icon("copy")}{t("Copy this position", "复制本局链接")}</button>
<a href="#agent">{t("Replay with an agent", "交给智能体复核")}{icon("down")}</a></div>
<p class="ec-note needs-js">{t("A record stores the counts, edited walk, separate folding example and current claim, including its verdict. A valid record can document a false claim.", "记录会保存计数、手选路线、单独的翻折示例，以及当前猜想和判定。记录复核通过，也可能意味着一条错误猜想被准确记录了。")}</p>
<p id="copy-state" role="status"></p>
</section>
<section class="ec-act" id="proof">
<div class="eyebrow">{t("The reveal", "谜底")} <b> / </b> ∀ k ∈ ℕ</div>
<h2>{t("Why the lead flips", "为什么会反超？")}</h2>
<ol class="ec-proof">
<li><h3>{t("Three piles, one spare", "三堆之间只差一个")}</h3>
<p>{t("Let u count second rows with Q ≡ 0. Each other residue has the same count v, by flipping every sign. At length zero the piles contain (1, 0, 0). After adding a sign, each pile receives from the two others. Thus u′ = 2v and v′ = u + v. The difference u − v reverses sign every step. It is exactly (−1)ᵏ.", "余数为 0 的第二行有 u 种。全部符号取反可交换余数 1 和 2，两堆各有 v 种。起初三堆是 (1, 0, 0)。每加一个符号，一堆从另外两堆各收一份，于是 u′ = 2v，v′ = u + v。差 u − v 每次恰好翻转符号，始终等于 (−1)ᵏ。")}</p></li>
<li><h3>{t("Keep only the first rows that matter", "只留下能制造差额的第一行")}</h3>
<p>{t("If 7 does not divide P, neither clock returns. If 21 divides P, both accept the same pile. Otherwise, for each P-row with 7 dividing P but 3 not dividing P, A accepts v choices and B accepts u. Each such row contributes +1 for odd k and −1 for even k.", "若 P 不是 7 的倍数，两边都回不来。若 P 是 21 的倍数，两边取同一堆。只剩下 P 能被 7 整除却不能被 3 整除的行。每一行让 A 取 v 种、B 取 u 种，所以奇数步贡献 +1，偶数步贡献 −1。")}</p>
<p class="ec-formula">{t("A − B = (−1)ᵏ⁺¹ × number of first rows with 7 ∣ P and 3 ∤ P", "A − B = (−1)ᵏ⁺¹ × 满足 7 ∣ P 且 3 ∤ P 的第一行数量")}</p></li>
<li><h3>{t("Seven one way, fourteen the other", "七步领先，十四步反超")}</h3>
<p>{t("P has the parity of k and lies between −k and k. The smallest eligible magnitudes are 7 for odd k and 14 for even k. At each first crossing only the all-plus and all-minus first rows work. Later we can always add cancelling pairs. So A leads at every odd k ≥ 7, B at every even k ≥ 14, and the rest tie.", "P 与步数 k 同奇偶，而且绝对值不超过 k。符合条件的最小奇数绝对值是 7，最小偶数绝对值是 14。刚好达到门槛时，只有全加、全减两行合格，所以都只差 2。往后可以成对补上正负号。于是奇数步从 7 起 A 更多，偶数步从 14 起 B 更多，其余都平局。")}</p></li>
</ol>
<aside class="ec-return"><h3>{t("Could we just rename the marks?", "会不会换个编号就一样？")}</h3>
<p>{t("A single sequence of signs tests a particular labelling. For the graph, count every ordered return instead. On each clock, adding the same offset to every position moves the start without changing any allowed jump. Relabelling a graph carries its walks bijectively to the new walks. The seventh-step counts 86 and 84 therefore rule out an isomorphism.", "一串符号只测试一种标记方式。若把每个刻度同时平移，允许的步长不变，所以从哪一格出发，回返总数都一样。图同构又会把走法一一对应起来。第七步的总数是 86 和 84，这才排除了两图同构的可能。")}</p></aside>
<p><a class="textlink" href="detective{end}">{t("Next puzzle · Can one question identify every clock?", "下一题 · 只问一次，能认出每只钟吗？")}{icon("arrow")}</a></p>
<div class="ec-sources"><h3>{t("What was checked?", "哪些结论经过了检查？")}</h3>
<p>{t("The original Lean project proves the two seventh powers of the adjacency matrices and nonisomorphism. The paper concerns a restricted family of abelian Cayley graphs.", "原项目用 Lean 核对两张图邻接矩阵的七次幂，并证明它们不同构。论文讨论的是受限的阿贝尔 Cayley 图。")}</p>
<div class="ec-row"><a href="reader{end}?file={file}#L181">rep21A_root7</a>
<a href="reader{end}?file={file}#L185">rep21B_root7</a>
<a href="reader{end}?file={file}#L206">degree4_representatives_noniso</a>
<a href="r/erdos934-abelian{end}">{t("Paper and scope", "论文及范围")}{icon("arrow")}</a></div>
<p>{t("The standalone companion proves the signed difference and comparison for the two four-choice recurrences for all k. Its bridge to graph walks is the one-to-one choice of a neighbour at every step. This bridge is explained here in words. The browser calculates integers and does not run Lean.", "独立附录证明了两种四选一递推在任意步数下的差额和大小关系。每个选项恰好对应一个邻点，因而这些递推计数图上的走法。这层衔接在这里用文字说明。浏览器使用整数计算，没有运行 Lean。")}</p>
<p>{t("The folding lemmas check the reflection separately. Folding twice gives the original row. The two return tests swap after a hit, and there is exactly one avoiding row for a fixed length when the starting height is off the walls.", "翻折的引理单独检查了配对。翻两次还原，触线后两种回返判据互换。当起点不在虚线上时，固定长度恰好有一行能避开所有虚线。")}</p>
<details class="ec-details" id="source"><summary>TwoClocks.gap · comparison · Fold{icon("down")}</summary>
<div class="ec-row"><a download="TwoClocks.lean" href="TwoClocks.lean.txt">{t("Save Lean file", "下载 Lean 源码")}</a>
{link("TwoClocks.lean", "GitHub · " + ref[:7])}<code>lean -DwarningAsError=true TwoClocks.lean</code></div>
<p>Lean 4.35.0 · import Init</p><pre><code>{escape(src)}</code></pre></details>
<details class="ec-details" id="agent"><summary>{t("Try the verifier or local MCP tools", "用本地程序或 MCP 工具复核")}{icon("down")}</summary>
<p>{t("Keep the downloaded JSON as receipt.json. In a checkout of this repository, run these commands with Python 3.11 or later. The checker recalculates the counts, the chosen path and the first exception. A valid record may describe a false conjecture.", "把下载的记录保存为 receipt.json。在仓库根目录用 Python 3.11 或更高版本运行以下命令，复算计数、路线和最早反例。记录真实与猜想正确是两件事。")}</p>
<pre>python atlas/echo/check.py count 7
python atlas/echo/check.py claim 0 even tie
python atlas/echo/check.py verify receipt.json</pre>
<p>{t("An agent with the optional local tools can call", "配好可选的本地工具后，智能体可调用")} <code>challenge_echo(start=0, kind="even", relation="tie")</code> {t("and return the smallest counterexample with a replay link. No model receives data from this page.", "并返回带重放链接的最早反例。本页不会向模型发送数据。")}</p>
<div class="ec-row">{link("README.md", t("Tool guide", "工具说明"))}{link("check.py", t("Check the checker", "查看复核程序"))}</div></details>
</div></section></article>"""
