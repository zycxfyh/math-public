"""A bilingual, printable question-design experiment on circulant graphs."""

from pathlib import Path

from ..data import git
from ..view import blob, icon
from . import dials

ROOT = Path(__file__).parent


def install(files):
    for name in ("dials.js", "detective.js", "detective.css"):
        files[name] = (ROOT / name).read_text(encoding="utf8")


def census(t, end):
    rows = []
    for n in dials.SIZES:
        one, two = (dials.plan(n, cap)["steps"] for cap in (1, 2))
        q = dials.probe(n, 7)
        if dials.probe(n, 17)["witness"]:
            raise ValueError(f"Step 17 must distinguish all representatives for {n}")

        def link(ks):
            query = f"n={n}&amp;k={ks[0]}" + (f"&amp;l={ks[1]}" if len(ks) == 2 else "")
            return f'<a href="detective{end}?{query}#board">{", ".join(map(str, ks))}</a>'

        rows.append(f"""<tr><th scope="row">{n}</th><td>{q["pairs"]}</td><td>{q["classes"]}</td>
<td><a href="detective{end}?n={n}&amp;k=7#board">{q["groups"]}/{q["classes"]}</a></td>
<td>{link(one)}</td><td>{link(two)}</td></tr>""")
    return f"""<div class="dt-table" role="region" tabindex="0" aria-label="{t("Census", "全表")}">
<table><caption>{t("Choose a reading to replay it. A comma means two fixed questions.", "点击表中读数可重放。逗号分开两个事先选定的问题。")}</caption>
<thead><tr><th scope="col">n</th><th scope="col">{t("Pairs", "组合")}</th><th scope="col">{t("Classes", "图类")}</th>
<th scope="col">{t("Groups at 7", "七步分组")}</th><th scope="col">{t("One", "只问一次")}</th>
<th scope="col">{t("Up to two", "最多两次")}</th></tr></thead><tbody>{''.join(rows)}</tbody></table></div>"""


def page(site):
    t, end = site.t, site.end
    title = t("Can one question identify every clock?", "只问一次，能认出每只钟吗？")
    desc = t("Choose a walk length. You learn only how many walks return to zero. Can two different clocks give the same answer?",
             "你选步数，只能听见一个回答。有多少种走法能回到 0？你能让每种钟给出不同的数吗？")
    ref = git("log", "-1", "--format=%H", "--", "atlas/echo")
    sizes = "".join(f'<option>{i}</option>' for i in dials.SIZES)
    lengths = "".join(f'<option>{i}</option>' for i in range(1, dials.LIMIT+1))
    faces = "".join(f"""<div class="dt-clock side-{s}"><span id="pair-{s}"></span>
<svg id="face-{s}" viewBox="0 0 248 248" role="img"></svg>
<strong id="count-{s}"></strong></div>""" for s in ("left", "right"))
    body = f"""<div class="subnav"><a href="echo{end}" class="back">{icon("prev")}{t("Two clocks", "两只钟")}</a>
<a href="#results">{t("All sizes", "查看全部尺寸")}{icon("down")}</a></div>
<article class="detective">
<div class="dt-intro"><div class="eyebrow">{t("Clock detective", "钟面侦探")} <b>/</b> 02</div>
<h1>{t(title, "只问一次，<wbr>能认出每只钟吗？")}</h1>
<p>{t("I hide a clock with two jump sizes. You name a length k. I tell you how many ordered walks from 0 return to 0 after exactly k jumps. Pick k so every type of clock gives a different answer.", "我藏起一只钟，只告诉你它有几格。你选步数 k，我报出从 0 恰走 k 步又回到 0 的走法数。怎样问，才能让每种钟的回答都不同？")}</p></div>
<noscript><p>{t("The complete test table and method are below. Enable JavaScript to compare individual clocks.", "下方有完整结果表和方法。启用脚本可以逐只对照。")}</p></noscript>
<section id="board" class="dt-board needs-js" aria-label="{t("Test a question", "测试问题")}">
<div class="dt-controls">
<label>{t("Marks", "格数 n")} <select id="size">{sizes}</select></label>
<label>{t("Length", "步数 k")} <select id="ask">{lengths}</select></label>
<label>{t("Add a question", "第二问")} <select id="extra"><option value="0">{t("None", "不加")}</option>{lengths}</select></label>
<span class="dt-stat" id="stat"></span></div>
<div class="dt-compare">
<div class="dt-center"><span id="center-title"></span><b id="signal"></b><span id="kind"></span></div>{faces}</div>
<div id="wide-counts"></div>
<div class="dt-answer" id="answer" role="status"></div>
<div class="dt-presets">
<button id="split" type="button"></button><button id="try-split" type="button" hidden></button><button id="one" type="button">{t("Find the best single question", "找最短的一问")}</button>
<button id="two" type="button">{t("Try up to two", "最多问两次呢？")}</button>
</div>
<p id="reason" role="status"></p>
</section>
<section class="dt-bar needs-js">
<div class="dt-line"><h2>{t("What does an extra step buy?", "多走一步，看得更清楚吗？")}</h2>
<div id="bar-label"></div></div>
<p>{t("Each column counts distinct answers at that length alone. Taller is better. Pick a column to ask just that question.", "柱子越高，只问这一个步数时能区分出的组就越多。点一根柱子，单独问它。")}</p>
<div id="bars"></div>
<div class="dt-links">
<button class="dt-try" data-case="21,8">{t("21 marks · try 8", "21 格，试问 8 步")}</button>
<button class="dt-try" data-case="25,7">{t("25 marks · try 7", "25 格，试问 7 步")}</button>
<button class="dt-try" data-case="45,9,10">{t("45 marks · try 9 and 10", "45 格，试问 9 和 10 步")}</button>
<button id="share">{icon("copy")}{t("Copy link", "复制链接")}</button>
<button id="download">{icon("download")}JSON</button>
</div><p role="status" id="copied"></p>
<p><a class="textlink" id="test-sizes" href="beyond{end}">{t("Test these lengths on all 22 sizes", "用这套问法挑战全部 22 种尺寸")}{icon("arrow")}</a></p></section>
<details class="dt-fold needs-js" id="answers"><summary>{t("Look inside every group", "拆开每一组，看所有钟面的回答")}{icon("down")}</summary>
<p>{t("Two jump sets in the same answer group may still give different answers at another length. Each row represents one graph up to renaming. Expand it for an explicit renaming of each jump set.", "这一次报出相同数字的两只钟，换个步数可能就能区分。下面一行是一种图。展开每一行，可以看哪些步长组合只差一次重新编号。")}</p>
<div id="groups"></div></details>
<section class="dt-text">
<div class="eyebrow">01 <b>/</b> {t("The rules", "玩法")}</div>
<h2>{t("What counts as the same clock?", "换了刻度，还是同一只钟吗？")}</h2>
<p>{t("For a known odd n, choose two different integers 1 ≤ a < b ≤ (n−1)/2. At each step add +a, −a, +b or −b modulo n. Repeats and backtracking count. Two clocks are the same type if a renaming preserves all edges. Disconnected clocks are included.", "已知奇数 n，在 1 到 (n−1)/2 中选两个不同的整数 a 和 b。每步加上 ±a 或 ±b，再对 n 取余。允许重复和折返，不同次序分别计数。若只需重新编号就能保留所有邻接关系，就算同一类。这里也包括不连通的钟。")}</p>
<p>{t("Try 21 marks and jumps 2 and 9. Multiply every mark by 11 modulo 21. The jumps become 1 and −6. This changes the drawing but gives a bijection of walks. It puts (2, 9) in the same class as (1, 6).", "试试 21 格上的步长 2 和 9。把每个刻度都乘 11，再对 21 取余。步长变成 1 和 −6，正反都允许，所以得到的正是步长 1 和 6 的那只钟。图形变了，走法却能一一对应。")}</p>
<div class="dt-relabel needs-js">
<label for="rename">{t("Try another jump set", "换一对步长")}</label> <select id="rename"></select>
<div class="dt-relabel-fig"><svg id="from" role="img" viewBox="0 0 248 248"></svg><b id="factor"></b><svg id="to" role="img" viewBox="0 0 248 248"></svg></div>
<p id="renamed"></p></div>
<p>{t("We first group pairs by all multipliers coprime to n. To exclude any further identifications, count returns for one representative of each group. Translation moves the starting point without changing counts. An isomorphism preserves those counts. A distinct reading for each representative therefore proves that the groups are exactly the graph types.", "先用所有与 n 互素的乘数组合出重新编号，把能互相变换的步长放在一类。还会漏掉其他同构吗？给每类挑一个代表。平移允许换起点，同构让走法一一对应，所以同构图的回返数一定相等。只要找到能区分全部代表的读数，就排除了额外的同构。")}</p>
</section>"""
    body += ending(t, end, ref)
    return site.page("detective", title, desc, body, ("dials", "detective"), active="experiments")


def ending(t, end, ref):
    source = blob(ref, "atlas/echo/dials.py")
    js = blob(ref, "atlas/echo/dials.js")
    guide = blob(ref, "atlas/echo/README.md")
    return f"""<section class="dt-text" id="results">
<div class="eyebrow">02 <b>/</b> {t("A finite census", "有限枚举")}</div>
<h2>{t("Seven works. Until you change the clock.", "问第七步，换只钟还管用吗？")}</h2>
<p>{t("At 21 marks the 45 choices reduce to 9 types. At length 6 they give 7 different answers. At 7 all 9 answers differ. At 8 two coalesce again at 6,020. Compare the", "21 格的 45 种选择归成 9 类。问六步能得到 7 种不同回答，七步时 9 个数全不同。第八步，两只钟又同时报出 6,020。回看") }
<a href="echo{end}?k=8#compare">{t("two clocks", "这两只钟")}</a>{t(".", "。")}</p>
<p>{t("At 25 marks, (1, 7) and (1, 10) both answer 140 at length 7. At length 5 their answers are 0 and 2. One question needs length 9 to identify all eight types. Ask for 5 and 6 together and the longest walk drops to 6.", "25 格时，步长 (1, 7) 与 (1, 10) 的钟在第七步都报 140，第五步却报 0 和 2。若只问一次，认全八类最短要九步。同时问五步和六步，最长就只需六步。")}</p>
<p>{t("The score is the largest length asked. Two questions are chosen in advance. We try lengths 1–28 in order of increasing score, preferring fewer questions and then a smaller first length. This measures the longest walk needed, not the total or the time to compute it.", "评分只看问题里的最大步数。两个问题须事先选好。搜索 1 到 28 步，先让最大步数尽量小，再优先少提问，最后选较小的首个步数。这项指标只衡量最长走法，另算总步数或计算用时会改变问题。")}</p>
<p><strong>{t("Try to beat a fixed strategy.", "试试挑战固定策略。")}</strong> {t("Of these 22 known sizes, asking for 7 works on 10. Asking for 17 works separately on every size. Allowing a second question reduces the best maximum length at 11 sizes. The 2,596 pairs include disconnected examples. This finite computation is separate from the paper and from the Lean proof for two specific recurrences.", "22 种尺寸中，固定问七步在 10 种尺寸上成功。已知格数后，固定问十七步在每种尺寸上都能认全。容许多问一次，11 种尺寸能再缩短最长步数。2,596 种步长组合含不连通的例子。这是另外的有限计算，与论文及两只特定钟的 Lean 递推证明分开。")}</p>
<p><a href="beyond{end}?k=17#sweep">{t("Can a perfect score survive a larger clock?", "全对的问法，遇上更大的钟还管用吗？")}{icon("arrow")}</a></p>
{census(t, end)}
</section>
<details class="dt-fold" id="tools"><summary>{t("Run the checker or an agent", "自己复算，或让智能体挑战")}{icon("down")}</summary>
<p>{t("The site propagates integer counts to four neighbours. The Python checker counts pairs of sign rows with binomial coefficients. For signs r,s the jump is ((a+b)r + (a−b)s)/2. Its four possible values are the four allowed moves.", "网页让整数计数逐步传到四个邻居。Python 则用二项式系数数两行符号。每列取 r、s 两个正负号，((a+b)r + (a−b)s)/2 的四个值刚好给出四种步长。")}</p>
<pre>python -B atlas/echo/dials.py probe 25 7
python -B atlas/echo/dials.py plan 25 2
python -B atlas/echo/dials.py verify clocks.json</pre>
<p>{t("Try asking an agent to test 7 on 25 marks, return the collision, and beat the best single question with two. A valid JSON record can still describe a losing question. The page uses no model.", "试着让智能体在 25 格上检验七步，交出未能区分的两只钟，再用两个问题挑战最短的一问。JSON 核验通过，也可能记录着一次失败的提问。网页不调用模型。")}</p>
<pre>probe_clocks(n=25, k=7)
plan_clocks(n=25, budget=2)
probe_clocks(n=25, k=5, second=6)</pre>
<div class="dt-links"><a href="{guide}">{t("MCP guide", "MCP 说明")}</a><a href="{source}">Python</a><a href="{js}">JavaScript</a><span>Git · {ref[:7]}</span></div>
</details></article>"""
