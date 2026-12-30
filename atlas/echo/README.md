# Two clocks, one walk

[Play](https://zycxfyh.github.io/math-public/echo.html) · [Watch](https://zycxfyh.github.io/math-public/film.html) · [Design a test](https://zycxfyh.github.io/math-public/detective.html) · [Beat it](https://zycxfyh.github.io/math-public/beyond.html) · [中文](#中文) · [Try a fold](https://zycxfyh.github.io/math-public/echo.html?k=7&first=7&pair=22#fold) · [Sample JSON](example.json) · [Paper](../../preprints/erdos934-abelian/README.md)

Take a walk on the integers modulo 21. Choose a signed jump of size
1 or 6 on A, 1 or 8 on B. Walks are ordered, with backtracking allowed.
Start at zero and count all ways to return after exactly *k* steps.
For the first six positive lengths the clocks agree. What happens next?

## Why the two extra walks change sides

Each pair of signs names one of the four moves on each clock.

| Signs | ++ | −− | +− | −+ |
| --- | ---: | ---: | ---: | ---: |
| A | 1 | −1 | −6 | 6 |
| B | 1 | −1 | 8 | −8 |

Let $P,Q$ be the sums of the first and second signs across the walk.
Twice the displacements on A and B are $-5P+7Q$ and $9P-7Q$.
Both require $7\mid P$ to return. The remaining tests are
$Q\equiv -P\pmod 3$ on A and $Q\equiv 0\pmod 3$ on B.

When $3\mid P$ the tests coincide. Otherwise follow the running sum of Q.
At the first height $h\equiv P\pmod 3$, reflect the rest of the walk
across that height. Each later height $y$ becomes $2h-y$. The reflection
exchanges the two target residues, and doing it again recovers the walk.
There is exactly one way to avoid that third residue. It zigzags,
ending on A's side in odd length and B's in even length.

Hence the signed gap A minus B equals $(-1)^{k+1}$ times the number
of first rows with sum divisible by 7 but not by 3. Their smallest
possible absolute sum is 7 for odd lengths and 14 for even lengths.
At the first crossing only the two constant first rows contribute.
One can extend either by a cancelling pair at any later length of the
same parity.

| k | A | B | A − B |
| ---: | ---: | ---: | ---: |
| 6 | 440 | 440 | 0 |
| 7 | 86 | 84 | +2 |
| 8 | 6,020 | 6,020 | 0 |
| 12 | 1,262,184 | 1,262,184 | 0 |
| 14 | 18,756,506 | 18,756,508 | −2 |

A single sign string depends on how we name the moves. Counting all
returns removes that dependence. Translation makes the count independent
of the starting vertex. The difference at seven rules out an isomorphism.

## Exact scope

- The [degree-four proof](../../lean/erdos934-abelian/proof/AbelianFourWinnerCandidate.lean#L181)
  gives both seventh-power entries and proves nonisomorphism.
- [TwoClocks.lean](TwoClocks.lean) is a separate, AI-assisted expository
  companion. It imports only `Init`. `TwoClocks.gap` and `comparison`
  prove the signed gap and the two thresholds for the four-choice recurrences
  for every natural length. The `Fold` namespace separately checks the
  reflection, its inverse, the target swap on a hit, and the existence,
  uniqueness and parity of the survivor for a fixed length starting off
  the walls. The identification of the recurrences with graph walks via
  the four distinct neighbours is explained above in prose.
- The companion sits outside the manuscript proof catalogue and its
  replay jobs. No claim about the unrestricted Erdős problem follows.
  Run the file directly with Lean 4.35.0 from the repository root.

```sh
lean -DwarningAsError=true atlas/echo/TwoClocks.lean
```

## Replay a record

Python 3.11+ and its standard library suffice. Run from the repository root.

```sh
python -B atlas/echo/check.py count 7
python -B atlas/echo/check.py fold 7 22
python -B atlas/echo/check.py claim 0 even tie
python -B atlas/echo/check.py verify atlas/echo/example.json
```

The last command checks the browser's `two-clocks/v1` record. The recorded
observation, hand-edited walk, independent folding example and current
claim can refer to different lengths. Counts are decimal strings.
The browser uses a transfer recurrence with BigInt and Pascal rows. The
verifier also checks using binomial coefficients. It reconstructs the
entire record and rejects extra fields, duplicate keys and changes of
type. The 32 KiB limit is ample for this reader. A valid record can
contain a false conjecture. It establishes reproducibility, not authorship.

The length slider covers 0–28 and a claim starts at 0–27 inclusive.
It can apply to `all`, `odd` or `even` lengths. Relations `A`, `B` and
`tie` mean strict A lead, strict B lead and equality. `notA` means A ≤ B
and `notB` means A ≥ B. The first allowed length in each nonempty
parity region suffices by `comparison`. A null `firstFailure` uses
that theorem for the infinite tail. Neither verifier runs Lean.
In the fold chooser the two constant first rows have sums ±7 or ±14.
The unpaired row is listed last, at index 43 or 5,462 respectively.

## Optional local tools

Use an MCP client that can launch a **stdio** server with the
[MCP Python SDK v2](https://py.sdk.modelcontextprotocol.io/v2/) available
to its Python interpreter. Tested with `mcp==2.4.1`. Run
`python -B /absolute/path/to/atlas/echo/server.py`. No API key,
model, remote endpoint or hosted service is required. The nine tools
are read-only. No tool takes a file path or runs user code.

| Call | What to ask next |
| --- | --- |
| `count_echo(k=7)` | Where do the two extra walks come from? |
| `reflect_echo(p=7, index=22)` | Flip after the third sign. Try index 43. |
| `challenge_echo(start=0, kind="even", relation="tie")` | Find the first exception and return its counts. |
| `verify_echo(receipt=…)` | Pass the JSON text of a downloaded record. Does it reproduce? |

For a complete [client example](mission.py), run the following with the same SDK.
The optional `--save` argument creates a new folder. Omit it for a read-only run.

```sh
python -B atlas/echo/mission.py --save run
python -B atlas/echo/dials.py verify run/counterexample.json
```

The client uses an explicit search policy. There is no language model.
It tests the shortest lengths first. Solving 21 sizes at length 15 and
only 18 at length 16 shows why a longer walk need not be better. It
finds a pair that defeats every shorter question, then finds a fresh
counterexample beyond the sample. The 38 calls include 19 recomputations.
`summary.json` records each call, the missed sizes and bilingual replay
links. `receiptFrom` refers to an adjacent file whose JSON is sent as text.
This exercises the local protocol. Independent browser algorithms are
compared in [the Node tests](../tests/dials.test.mjs).

A prompt to try in a tool-enabled conversation is *Test whether all even
lengths tie. Give me the first exception and a replay link, then show
the last unpaired row for that length. Explain why the visual pattern
persists beyond the slider.*

For an inline [MCP App](https://modelcontextprotocol.io/extensions/apps/overview),
optionally build the view before starting the server. This is the only
step that uses npm dependencies for the chat view. In a compatible host,
`reflect_echo` then returns an interactive diagram. Hosts can still use
the structured result on its own. The view reuses the reader's own
folding code and requests another result only on a recheck. Its
third-party notices are built alongside `dist/fold.html`.

```sh
npm --prefix atlas/echo/chat ci --ignore-scripts --no-audit --no-fund
npm --prefix atlas/echo/chat run build
python -B atlas/echo/test_mcp.py
```

Reader tests are `python -B -m unittest atlas.tests.test_echo atlas.tests.test_dials` and
`node --test atlas/tests/echo.test.mjs atlas/tests/dials.test.mjs`. See [the atlas](../README.md)
for browser checks.

## 中文

[开始玩](https://zycxfyh.github.io/math-public/echo.zh.html) · [看短片](https://zycxfyh.github.io/math-public/film.zh.html) · [钟面侦探](https://zycxfyh.github.io/math-public/detective.zh.html) · [构造反例](https://zycxfyh.github.io/math-public/beyond.zh.html) · [试一次翻折](https://zycxfyh.github.io/math-public/echo.zh.html?k=7&first=7&pair=22#fold) · [检验猜想](https://zycxfyh.github.io/math-public/echo.zh.html#challenge)

从 0 出发，每一步可走四个方向，允许重复顶点和边。前六步都打平，第七步 A 多两种，第八步又相同，第十四步 B 多两种。

把每步写成一对正负号，两行分别求和为 P、Q。两边回返都要求 P 能被 7 整除。A 还要求 Q 与 −P 模 3 同余，B 要求 Q 是 3 的倍数。当 P 也是 3 的倍数时，两边完全相同。否则让 Q 的累计和在第一次走到与 P 模 3 同余的高度时翻折，后面的符号全部取反。两条回返路线就配上了。始终避开这条线的唯一走法是来回锯齿，奇数步归 A，偶数步归 B。

原项目的 [Lean 证明](../../lean/erdos934-abelian/proof/AbelianFourWinnerCandidate.lean#L181) 核对了图的七步计数和不同构。[独立附录](TwoClocks.lean) 检查任意步数的递推比较，以及翻折为什么可逆、哪种路线会落单。递推与图的对应在正文中用四个邻点说明。这份讲解不改变原论文或其证明清单，也不涉及一般情形的解答。

在仓库根目录按上方命令运行。`check.py` 只用 Python 标准库。`verify` 的输入是下载的 JSON 文件，`verify_echo` 接收 JSON 文本。复核通过表示记录和重算结果一致，即使记录中写的是一条后来被反例推翻的猜想。

智能体可选用 `server.py` 提供的九个本地只读工具。试着让它“找出所有偶数步都打平的最早反例，给出两边计数和重放链接，再显示该步数最后一行没有搭档的走法”。构建可选的对话界面后，支持 MCP Apps 的客户端可以在回答里继续翻折。普通读者打开网页即可，无需安装这些组件。

安装上述 MCP SDK 后，用 `python -B atlas/echo/mission.py --save run` 在新目录保留一次完整的本地实验。[这个客户端](mission.py)按确定的策略逐一尝试步数，记录失败的格数，寻找同时挡住所有更短问法的一对钟，再换一对更大的钟。38 次调用中有 19 次是复算。无需模型或密钥。查看 `run/summary.json`，或用 `python -B atlas/echo/dials.py verify run/counterexample.json` 复算最后的记录。

## Clock detective · 钟面侦探

In the built site open `film.zh.html` or `film.html` for a 96-second
animated proof with chapter links. Open `detective.zh.html` or
`detective.html` to try a single question or two questions fixed in advance.
Choose the longest length as the cost. The domain is odd sizes 9 through
51 and lengths 1 through 28. Disconnected clocks are included.
The census is a finite computation. The browser uses walk counts and
Python independently counts pairs of sign rows. The 2,596 jump pairs
across the catalogue are grouped at each size by multiplication by units.
Each multiplier gives a relabelling. At each size, length 17 separates
all representatives, so the 216 orbits in total are exactly the graph
types. At 51 marks, (1,16) and (1,18) agree up through length 16. This
makes 17 optimal for this sample, even allowing any list of shorter tests.

Try `beyond.html` to test all 22 sizes together or build an example
for any limit from 0 to 126. Open `beyond.zh.html` for Chinese. The
browser's downloaded `sweep.json` and `horizon.json` work with the
same `verify` command. To resolve ties between strategies, prefer fewer
questions and then the smaller first length.

```sh
python -B atlas/echo/dials.py probe 25 7
python -B atlas/echo/dials.py plan 25 2
python -B atlas/echo/dials.py verify clocks.json
python -B atlas/echo/dials.py sweep 17
python -B atlas/echo/dials.py horizon 17
lean -DwarningAsError=true atlas/echo/Horizon.lean
```

| Additional local tool | What it checks |
| --- | --- |
| `probe_clocks(n=25, k=7)` | The two colliding graphs and the first length telling them apart. |
| `plan_clocks(n=25, budget=2)` | The smallest maximum length. Try 5 and 6 together. |
| `sweep_clocks(k=17)` | All 22 sizes separately. |
| `outlast_clocks(limit=17)` | A connected pair of size 57 which agrees for every length through 18. |
| `verify_clocks(receipt=…)` | Recompute a clock-detective/v1, clock-sweep/v1 or clock-horizon/v1 record from JSON text. |

For any length limit pick m = 6t + 7 larger than that limit. On 3m
marks use ±1 and ±(m−1) versus ±1 and ±(m+1). Encode the two
positions as P−mR and P+mR with P the direction sum and R the signed
number of long choices. Before m steps only P = 0 can return, so the
tests agree. At m steps each boundary P = ±m contributes one extra
return on the first clock. Indeed the difference between the numbers
of subsets of sizes 1 and 2 modulo 3 has period six, starting at length
zero with 0, 1, 1, 0, −1, −1. [Horizon.lean](Horizon.lean) proves
the first difference and excludes any adjacency-preserving bijection on
residues. This expository example is independent of the paper and its
formalization inventory. No priority claim is made.

短片的八个章节可以直接跳转到相应的走法。钟面侦探在 22 种已知
格数上检验提问策略，两个问题须事先选好。固定问 17 步在这 22 种
尺寸上均能认全。运行上面的 horizon 命令，换成 57 格的两只钟，
前 18 步全部一样，直到第 19 步才出现差别。生成器允许上限 0 到
126。独立 Lean 附录对任意自然数上限证明了这个构造。该结论讨论
回返计数随格数变化的局限，不回答一般的 Erdős 问题。
