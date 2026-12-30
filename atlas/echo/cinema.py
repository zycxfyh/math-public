"""A 96-second bilingual short. The text below stands alone without scripting."""

from pathlib import Path

from ..data import git
from ..view import blob, icon

ROOT = Path(__file__).parent


def install(files):
    for name in ("film.js", "score.js", "play.js", "film.css"):
        files[name] = (ROOT / name).read_text(encoding="utf8")


def chapters(t, end):
    return [
        (0, t("Guess the seventh", "猜第七步"), "echo"+end+"?k=6#compare",
         t("Start at 0 on two clocks with 21 marks. Jump ±1 or ±6 on A, ±1 or ±8 on B. Repeats count. Through step 6 both give the same counts, ending at 440. At step 7, A has 86 returns and B has 84 among 16,384 ordered walks each.",
           "两只 21 格的钟都从 0 出发。A 每次走 ±1 或 ±6，B 走 ±1 或 ±8，可以折返。前六步的回返数都一样，第六步都是 440。第七步各有 16,384 种有序走法，A 有 86 种回家，B 有 84 种。")),
        (22, t("Two signs", "两行符号"), "echo"+end+"?k=7#tapes",
         t("Use two signs for each step. On A and B respectively, ++ gives (+1,+1), −− gives (−1,−1), +− gives (−6,+8), and −+ gives (+6,−8). Call the sums of the first and second rows P and Q.",
           "把每步写成一列两个符号。依次写出 A、B 的步长，++ 对应 (+1,+1)，−− 对应 (−1,−1)，+− 对应 (−6,+8)，−+ 对应 (+6,−8)。把上下两行的和记为 P、Q。")),
        (31, t("Why seven?", "为什么是七？"), "echo"+end+"?k=7#tapes",
         t("Twice the displacements are −5P + 7Q and 9P − 7Q. A return needs a multiple of 21. Both expressions reduce to 2P modulo 7. Thus 7 divides P. In seven steps P can only be +7 or −7 for a return.",
           "两倍位移分别是 −5P + 7Q 和 9P − 7Q。回家需要位移是 21 的倍数。两式对 7 取余都等于 2P 的余数，所以 7 必须整除 P。走七步时，要回家就只剩 +7 或 −7 两种可能。")),
        (41, t("Three piles", "三个余数"), "echo"+end+"?k=7#proof",
         t("Modulo 3, A needs P + Q to vanish and B needs Q to vanish. Set P = +7. The 128 second rows give 42, 43 and 43 possibilities with remainders 0, 1 and 2. A takes remainder 2 and B takes 0. Neither accepts 1.",
           "模 3 看，A 要 P + Q 的余数为 0，B 要 Q 的余数为 0。固定 P = +7，128 条第二行中，余 0、1、2 的分别有 42、43、43 条。A 收余 2，B 收余 0，都不收余 1。")),
        (49, t("Fold at the first hit", "沿第一次触线翻折"), "echo"+end+"?k=7&first=7&pair=22#fold",
         t("Read −++++++ as down once and up six times. The running sum first hits a height congruent to 1 at step 3. Reflecting the tail across that height sends the end from 5 to −3. The partner is −++−−−−. A second fold restores the original.",
           "以 −++++++ 为例，先下一格再连上六格。第 3 步首次走到余 1 的高度，正好是 1。沿它翻折后半段，终点从 5 变成 −3。搭档是 −++−−−−。再翻一次就还原了。")),
        (61, t("One stays behind", "还有一条落单"), "echo"+end+"?k=7&first=7&pair=43#fold",
         t("To avoid all heights congruent to 1, the running sum must alternate between 0 and −1. The seven-step survivor ends at −1 and belongs to A. Negating all signs handles P = −7. Each sign of P gives 42 pairs and one extra walk for A.",
           "为了躲开所有余 1 的高度，累计和只能在 0 与 −1 之间往返。七步后停在 −1，归 A。P = −7 时把符号全部反过来。两边各有 42 对，另外各有 1 条归 A。")),
        (77, t("Try an even length", "让偶数步翻盘"), "echo"+end+"?k=14&first=14&pair=5462#fold",
         t("Lengths 8, 10 and 12 tie. At 14 only P = 0 or ±14 can work. P = 0 uses identical tests. With P = ±14 the unpaired second rows end at 0, so B gets two extra walks. The counts are 18,756,506 and 18,756,508.",
           "走 8、10、12 步都打平。走 14 步，P 只能是 0 或 ±14 才有可能回家。P = 0 时两边条件相同。P = ±14 时，落单的第二行都回到 0，B 多两条。计数分别是 18,756,506 和 18,756,508。")),
        (88, t("Sixteen pairs of notes", "听前十六拍"), "echo"+end+"?k=14&start=0&kind=even&relation=tie#challenge",
         t("Listen to lengths 1–16. A rising pair means A leads, a falling pair B, equal notes a tie. A leads at 7, 9, 11, 13, 15. B leads at 14 and 16. The full proof gives A at every odd length from 7, B at every even length from 14, and ties elsewhere.",
           "依次听 1 到 16 步。两音上行表示 A 更多，下行表示 B 更多，同音表示一样多。A 在 7、9、11、13、15 步领先，B 在 14、16 步领先。完整证明说明了为什么奇数步从 7 起 A 多，偶数步从 14 起 B 多，其余打平。")),
    ]


def page(site):
    t, end = site.t, site.end
    title = t("Two clocks and two extra walks", "两只钟，多出来的两条路")
    desc = t("A 96-second animated proof. Stop on a frame, then open the exact mathematical experiment.",
             "一部 96 秒的数学短片。停在某个镜头，亲手检查画面里的走法。")
    ref = git("log", "-1", "--format=%H", "--", "atlas/echo")
    chapters_html = ""
    for i, (sec, name, url, copy) in enumerate(chapters(t, end)):
        timestamp = f"{sec//60:02d}∶{sec%60:02d}"
        chapters_html += f"""<li data-start="{sec}"><div class="fm-line">
<button class="jump needs-js" data-sec="{sec}" aria-label="{t('Show frame', '跳转到')} {timestamp} {name}">{timestamp} {icon("next")}</button>
<h3>{name}</h3></div><p>{copy}</p>
<a href="{url.replace('&', '&amp;')}">{t("Try this part", "动手试这一段")} {icon("arrow")}</a></li>"""
    body = f"""<div class="subnav"><a href="echo{end}">{icon("prev")}{t("Two clocks", "两只钟")}</a>
<a href="#script">{t("Read the transcript", "阅读文字版")}{icon("down")}</a></div>
<article class="cinema">
<div class="fm-top"><div class="eyebrow">{t("Animated proof", "数学短片")} <b>/</b> 01 ∶ 36</div><h1>{title}</h1></div>
<noscript><p>{t("Use the transcript below or enable JavaScript to watch.", "可直接阅读下方文字版。启用脚本可观看短片。")}</p></noscript>
<div class="fm-screen needs-js" id="screen">
<canvas id="movie" width="1600" height="900" role="img" aria-label="{t('Animated graphs, signs and the reflection of a walk. Transcript below.', '钟面、符号和走法翻折动画。下方有完整文字版。')}"></canvas>
<div class="fm-control"><button type="button" aria-pressed="false" id="play">{t("Play", "播放")}</button>
<label class="sr" for="seek">{t("Time in seconds", "时间，单位秒")}</label>
<input type="range" min="0" max="96" step="0.1" value="0" id="seek">
<span id="elapsed"></span>
<button type="button" aria-pressed="true" id="audio">{t("Sound on", "声音开")}</button>
<button type="button" id="expand" hidden>{t("Full screen", "全屏")}</button></div>
<p id="fm-warning" role="status"></p>
</div>
<div class="fm-bar needs-js"><b id="caption"></b>
<a id="open-example" href="echo{end}">{t("Try this scene", "亲手试当前镜头")}{icon("arrow")}</a>
<button type="button" id="copy-frame">{icon("copy")}{t("Share this frame", "分享这一帧")}</button></div>
<p id="copied" role="status"></p>
<div class="fm-strip needs-js" role="group" aria-label="{t('Chapters','分段')}"></div>
<section id="script"><h2>{t("The story, one move at a time", "跟着镜头自己走一遍")}</h2>
<p>{t("Jump to a time to pause there, or go straight to a worked example. The browser draws each frame and synthesizes the music locally. The last 16 pairs of notes encode which clock leads.", "点时间停在对应镜头，或直接进入实验。画面和音乐都由浏览器本地生成。片尾 16 组音符只表示哪只钟领先，不编码相差多少。")}</p>
<ol>{chapters_html}</ol></section>
<div class="fm-nav"><a href="echo{end}#proof">{t("Read the proof", "阅读完整证明")} {icon("arrow")}</a>
<a href="detective{end}">{t("Try the next challenge", "下一题，钟面侦探")} {icon("arrow")}</a>
<a href="{blob(ref,'atlas/echo/film.js')}">{t("Scene code", "镜头源码")}</a>
<a href="{blob(ref,'atlas/echo/score.js')}">{t("Score", "配乐源码")}</a></div></article>"""
    return site.page("film", title, desc, body, ("echo-engine", "vendor/qrcode", "film", "score", "play"),
                     active="experiments")
