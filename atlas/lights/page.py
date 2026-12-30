"""A bilingual puzzle about two hyperplanes and a lamp neither colour touches."""

from html import escape
from pathlib import Path

from ..data import git
from ..view import blob, icon
from .puzzle import classes, code

ROOT = Path(__file__).parent


def install(files):
    for asset in ("engine.js", "lights.js", "lights.css"):
        files["light-engine.js" if asset == "engine.js" else asset] = (ROOT / asset).read_text(encoding="utf8")
    files["seventh-light.svg"] = (ROOT / "boards/start.svg").read_bytes()
    files["SeventhLight.lean.txt"] = (ROOT / "SeventhLight.lean").read_bytes()


def board(t):
    return f"""<section id="board" aria-label="{t("Puzzle board", "灯盘")}" class="gl-board needs-js">
<div class="gl-panel">
<div class="gl-control">
<div class="gl-line gl-level">
<button id="prev-level" aria-label="{t("Previous puzzle", "上一题")}">{icon("prev")}</button>
<a href="#levels" id="stage"></a>
<button id="next-level" aria-label="{t("Next puzzle", "下一题")}">{icon("next")}</button>
</div>
<div class="gl-palette" role="group" aria-label="{t("Pin colour", "光钉颜色")}">
<button id="set-a" aria-pressed="true"><i aria-hidden="true"></i>{t("Mint", "青色")} <span id="stock-a"></span></button>
<button id="set-b" aria-pressed="false"><i aria-hidden="true"></i>{t("Amber", "橙色")} <span id="stock-b"></span></button>
</div>
</div>
<div class="gl-field">
<div class="gl-top" aria-hidden="true"><span>01</span><span>00</span><span>10</span><span>11</span></div>
<div class="gl-side" aria-hidden="true"><span>10</span><span>00</span><span>01</span><span>11</span></div>
<div class="gl-grid">
<svg id="beams" viewBox="0 0 400 400" aria-hidden="true"></svg>
<div id="lamps" role="group" aria-label="{t("Sixteen lamps. Use Tab or arrow keys, then Space.", "16 盏灯。用 Tab 或方向键移动，空格选择。")}"></div>
</div>
<div class="gl-legend"><span><i></i>{t("Target", "目标")}</span><span><i></i>{t("Pinned", "手动")}</span>
<span><i></i>{t("Automatic", "自动")}</span><span><i></i>{t("Both", "双色")}</span></div>
</div>
<div class="gl-answer">
<div class="gl-score"><span id="progress"></span><span id="share-count"></span><span id="surplus"></span></div>
<div class="gl-feedback" role="status" aria-atomic="true"><strong id="state"></strong><p id="tip"></p></div>
<div class="gl-line gl-buttons">
<button id="undo">{t("Undo", "撤销")}</button><button id="clear">{t("Clear", "清空")}</button>
<button id="hint">{t("One hint", "提示一步")}</button>
<button id="forward" hidden>{t("Next", "下一题")}{icon("next")}</button></div>
<details class="gl-rules"><summary>{t("How to play", "怎么玩")}{icon("down")}</summary>
<p>{t("Pin up to four target lamps per colour. Click any pin again to remove it. Three corners of a rectangle in one colour light the fourth. A new light can trigger another rectangle. Only the gold-ringed targets should be lit.", "每种颜色最多放四枚光钉，再点一次可取下。同色亮起矩形的三个角，第四个角会自动亮，亮起的灯还能继续补角。最后只允许带金边的目标灯亮着。")}</p>
<p>{t("The rectangles live in four dimensions. The numbers along the edges show which bits change. Lines only connect corners. Lamps passed along the way stay as they were.", "矩形在四维空间里。边栏数字标出发生变化的位。线只连接角点，画面上途经的灯不受影响。")}</p>
<p>{t("For a bonus, leave every two-colour lamp unpinned. The hint suggests one edit towards the nearest bonus solution. A and B switch colours. Z undoes a move.", "加分挑战要求所有双色灯都不插钉。提示给出离当前局面最近的加分解所需的一步。键盘 A、B 换色，Z 撤销。")}</p>
</details></div>
</div>
<div class="gl-foot"><div><code id="board-code"></code>
<button id="spin">{t("Try a symmetry", "换个朝向")}</button></div>
<div><button id="share-board">{icon("copy")}{t("Copy position", "复制局面链接")}</button>
<button id="download">{icon("download")} JSON</button></div>
</div><p id="gl-status" role="status"></p></section>"""


def steps(t, end):
    return f"""<section class="gl-reading needs-js" id="why">
<div class="eyebrow">01 <b>/</b> {t("Follow a beam", "追踪一道光")}</div>
<h2>{t("Which lamp lit itself?", "哪盏灯是自己亮的？")}</h2>
<p>{t("A label stands for four bits. The row gives the first two digits on the screen and the column gives the last two. Opposite corners of a rectangle have the same sum in every coordinate. Add the digits one column at a time, without carrying.",
"编号用四位二进制表示，行标放在左边两位，列标放在右边两位。矩形两条对角线的端点分别相加，每一位的结果都相同。逐位加，别进位。")}</p>
<div class="gl-trace"><div id="ray-list" role="group" aria-label="{t("Automatic lights", "自动点亮的灯")}"></div>
<p id="no-ray"></p>
<div id="addition" hidden><figure><div id="identity"></div><figcaption id="why-lit"></figcaption></figure></div></div>
<p><a href="#board">{t("Return to the board", "回到灯盘")}</a> · <a id="gl-solid" href="cube{end}?mask=0357&amp;mode=minimum&amp;view=3d">{t("See these vertices in 3D", "旋转查看这些顶点")}{icon("arrow")}</a></p>
</section>"""


def theory(t, end):
    return f"""<section class="gl-reading" id="geometry">
<div class="eyebrow">02 <b>/</b> {t("From lamps to planes", "从灯到超平面")}</div>
<h2>{t("One lamp can save an entire plane", "一盏灯，省掉一整个超平面")}</h2>
<p>{t("Each colour represents the vertices on one affine hyperplane of the four-cube. Picture the first puzzle. Put mint pins at 2, 4, 6 and amber pins at 1, 8, 9. Both light 0 for free.", "每种颜色代表四维立方体中落在同一个仿射超平面上的顶点。看第一题，在 2、4、6 插青色钉，在 1、8、9 插橙色钉，0 号灯会被两边同时点亮。")}</p>
<div class="gl-eqs">
<div><strong>x₁ + x₄ = 0</strong><span>0　2　4　6</span></div>
<div><strong>x₂ + x₃ = 0</strong><span>0　1　8　9</span></div></div>
<p>{t("Here x₁ is the rightmost bit. Every plane obeys the corner rule. If a + b = c + d and a linear form takes the same value on a, b and c, it must take that value on d as well.",
"这里 x₁ 是最右边的一位。超平面一定遵守补角规则。若 a + b = c + d，一个线性函数在 a、b、c 上取相同的值，那么在 d 上也只能取这个值。")}</p>
<details><summary>{t("Why must the two colours share 0?", "为什么两种颜色必须共用 0？")}{icon("down")}</summary>
<p>{t("A colour at 0 cannot meet both triples. Taking one lamp from each triple with 0 would force their vector sum, always outside the target. So that colour misses a whole triple. The other colour must cover that triple, forcing 0 again. The same reasoning fixes the first colour on the other triple.", "点亮 0 的颜色不能同时碰到两组三盏灯。从两组各取一盏，加上 0，就会强制点亮两向量之和，而这盏灯不在目标里。所以这种颜色会完全错过其中一组。另一种颜色必须包下这组三盏，又会点亮 0。对它用同样的推理，第一种颜色也就确定了。")}</p>
<p>{t("The stored disjoint certificate uses three planes. With the shared corner two suffice. One plane cannot contain the origin and all four coordinate unit vectors.", "仓库原有的互不重叠证书用了三个超平面。允许共用这个角，两个就够了。单个超平面容不下原点和全部四个坐标单位向量。")}</p>
<a href="lights{end}?mask=0357&amp;a=0054&amp;b=0302#board">{t("Replay both forced corners", "重放两次补角")}</a>
</details>
<details id="trap"><summary>{t("A trap. Is the rectangle rule enough for every set?", "隐藏题。所有满足补角规则的集合都能用一个超平面截出吗？")}{icon("down")}</summary>
<p>{t("Try lamps 0, 3, 5 and 6 alone. No three complete a rectangle. How many lamps must a hyperplane through all four contain?",
"只点亮 0、3、5、6。没有三个点能补出矩形。经过这四盏灯的超平面至少会点亮几盏？")}</p>
<div class="gl-quiz needs-js"><div id="little" aria-hidden="true"></div>
<div class="gl-line"><button data-vote="4">4</button><button data-vote="6">6</button><button data-vote="8">8</button></div>
<p role="status" id="judge"></p></div>
<details id="solution"><summary>{t("Check the equation", "看方程")}{icon("down")}</summary>
<p>{t("The constant must be zero. The first three coefficients satisfy a+b = a+c = b+c = 0. Over the reals this forces all three to vanish. Only the fourth coefficient can remain, so the plane is x₄ = 0. All eight lamps 0 through 7 light up.", "常数项必须是 0。前三个系数满足 a+b = a+c = b+c = 0，在实数上只能全为零。只剩第四个系数，超平面是 x₄ = 0，编号 0 到 7 的八盏灯全会亮。")}</p>
<a href="cube{end}?mask=0069&amp;mode=minimum">{t("Try to cover just those four lamps", "试着只覆盖这四盏灯")}</a>
</details></details></section>"""


def levels(t, end):
    rows = []
    for i, (s, orbit) in enumerate(classes().items(), 1):
        desc = t(f"Puzzle {i}, {s.bit_count()} lamps, {len(orbit)} versions",
                 f"第 {i} 题，{s.bit_count()} 盏灯，{len(orbit)} 个朝向")
        rows.append(f'<a data-target="{code(s)}" href="lights{end}?mask={code(s)}#board" '
                    f'aria-label="{i:02d} · {desc}"><b>{i:02d}</b></a>')
    def group(start, stop, size):
        return (f'<div><h3>{size} {t("lamps", "盏灯")}</h3>'
                f'<div class="gl-picks">{"".join(rows[start:stop])}</div></div>')
    return f"""<section id="levels" class="gl-reading"><div class="eyebrow">03 <b>/</b> {t("The collection", "全部题目")}</div>
<h2>{t("4,080 boards, 18 puzzles", "4,080 面灯盘，18 道题")}</h2>
<p>{t("Start with any board. Each has exactly one final pair of lit sets, up to swapping the colours. The pins can be different. Try a symmetry to move your pins to an equivalent board. Switch back with Undo.", "可以任选一题。每题最终亮灯的两组位置都唯一，交换两种颜色算同一个解。插钉的位置可以不同。点击“换个朝向”，你的光钉会跟着坐标变换，点击“撤销”可返回原局面。")}</p>
<div class="gl-deck">{group(0, 8, 7)}{group(8, 15, 9)}{group(15, 18, 10)}</div>
<p>{t("Consider all 65,536 subsets of the 16 vertices. Exactly 4,080 need three disjoint plane traces but only two if they can overlap. They break into 18 classes under the 384 symmetries. The 7- and 9-lamp boards require one shared vertex, the 10-lamp boards two.", "16 个顶点共有 65,536 种子集。恰有 4,080 种目标需要三个互不重叠的超平面截集，但允许重叠时只需两个。在 384 个对称变换下，它们分为 18 类。7 盏和 9 盏的题必须共用一个顶点，10 盏的题必须共用两个。")}</p>
</section>"""


def sources(t, revision, lean):
    def link(name):
        return blob(revision, "atlas/lights/" + name)
    return f"""<section class="gl-reading" id="proof">
<div class="eyebrow">04 <b>/</b> {t("Reproduce it", "自己核验")}</div>
<h2>{t("What has been checked?", "哪些结论已经核验？")}</h2>
<p>{t("The Lean companion proves uniqueness under the rectangle rule on the 18 representative boards. It checks two integer equations on each board. The count of boards, symmetry classes and pin choices comes from separate exhaustive programs. This page runs no Lean code.", "独立 Lean 附录证明了 18 道代表题在补角规则下解的唯一性，并逐题检查两个整数系数方程。灯盘总数、对称分类和起手数由另外的程序穷举。网页不运行 Lean。")}</p>
<p><a href="{link("SeventhLight.lean")}" id="proof-line">{t("Lean source", "Lean 源码")}</a> ·
<a href="SeventhLight.lean.txt" download="SeventhLight.lean">{t("Save file", "下载文件")}</a> ·
<a href="{link("README.md")}">{t("Derivation and tests", "推导和测试")}</a></p>
<details id="source"><summary>{t("Read the proof", "展开证明")}{icon("down")}</summary>
<pre tabindex="0">lean -DwarningAsError=true SeventhLight.lean</pre>
<pre tabindex="0"><code>{escape(lean)}</code></pre></details>
<details id="agent"><summary>{t("Ask for a hint or verify a position", "请智能体提示一步，或验证当前局面")}{icon("down")}</summary>
<p>{t("Save the board as JSON. From a checkout use Python 3.11+ to replay the coloured pins. A valid position can still be unfinished.", "下载灯盘的 JSON。在仓库根目录运行 Python 3.11 或以上版本，复算两色起手。复核通过的局面也可能还没解完。")}</p>
<pre tabindex="0">python -B -m atlas.lights.puzzle verify lights.json
python -B -m atlas.lights.puzzle hint 0357 --a 2 4</pre>
<p>{t("For a local assistant with the optional MCP tools, copy the request below. It includes the pins and asks for just one reversible edit.", "如果本地助手已接入可选的 MCP 工具，复制下方请求。它包含当前两色的钉子，只要求提示一次可撤销的操作。")}</p>
<pre id="handoff" class="needs-js" tabindex="0"></pre>
<button class="copy needs-js" data-copy="handoff">{icon("copy")}{t("Copy request", "复制请求")}</button>
<p><a href="{link("server.py")}">MCP</a> · <a href="{link("puzzle.py")}">Python</a> · <a href="{link("engine.js")}">JavaScript</a></p></details></section>"""


def page(site):
    t, end = site.t, site.end
    ref = git("log", "-1", "--format=%H", "--", "atlas/lights")
    title = t("The Seventh Light", "第七盏灯")
    desc = t("Light all and only the gold rings. Three corners in one colour light the fourth. Can you light the same lamp twice without touching it?",
             "让带金边的灯全亮，其余保持熄灭。同色点亮矩形的三个角，第四个角就会自己亮。能让一盏没碰过的灯同时亮起两种颜色吗？")
    lean = (ROOT / "SeventhLight.lean").read_text(encoding="utf8")
    body = f"""<div class="subnav"><a href="experiments{end}">{icon("prev")}{t("Experiments", "交互实验")}</a>
<a href="#levels">{t("All 18 puzzles", "全部 18 题")}{icon("down")}</a></div>
<article class="gl"><div class="gl-intro">
<div class="eyebrow">{t("Four-cube", "四维立方体")} <b>/</b> {t("A puzzle in two colours", "双色谜题")}</div>
<h1>{title}</h1><p>{desc}</p></div>
<noscript><p>{t("Enable JavaScript to play, or read the worked example below.", "开启 JavaScript 可玩游戏，下方有完整的第一题解法。")}</p></noscript>
{board(t)}{steps(t,end)}{theory(t,end)}{levels(t,end)}{sources(t,ref,lean)}</article>"""
    return site.page("lights", title, desc, body, ("light-engine", "lights"), active="experiments")
