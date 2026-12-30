# The Seventh Light

**[Play here on GitHub](PLAY.md)** · [Interactive board](https://zycxfyh.github.io/math-public/lights.html) · [中文](#中文) · [Lean companion](SeventhLight.lean) · [Four-cube census](../COVERS.md)

Light the gold rings and keep the other lamps dark. Place up to four pins of each
colour, at most one pin at each target. When three corners of a rectangle are lit in
the same colour, the fourth lights automatically in that colour. Repeat to a fixed
point. A lamp can glow in both colours. For the bonus, every such lamp must be
free of pins.

## What counts as a rectangle?

A label gives the four binary coordinates of a cube vertex. The first coordinate
is the least significant bit, as in the [research project](../../lean/p064-exact-cover4/README.md).
The board places the two high bits down the side and the two low bits across the top.
Only these bits determine the geometry. Edges can cross unlit lamps in the drawing.

Opposite corners obey $u+v=w+z$ over the ordinary integers, coordinate by
coordinate. Given $u,v,w$, the fourth point $z=u+v-w$ is a cube vertex exactly
when the coordinates in which $u$ differs from $w$ are disjoint from those in
which $v$ differs from $w$. This makes the two nonzero edge vectors orthogonal.
There are 100 rectangles and 400 choices of which corner to fill.

On the first board, $2+4=6+0$ and $1+8=9+0$ hold as **vector** equalities
of the four bits. Both colours reach 0. Any plane containing three of those
corners contains the fourth, by linearity.

**Why must the colours share 0?** A colour at 0 cannot touch both triples
$\{2,4,6\}$ and $\{1,8,9\}$. Otherwise it would light the sum of one point
from each triple, outside the target. The other colour must therefore take
one whole triple, forcing 0 again. Apply the same argument to that colour.
Both final sets are forced. The [two equations and the disjoint certificate](../COVERS.md#a-seven-vertex-example)
show how sharing one vertex saves a plane.

## An important failure

The rule is necessary for hyperplane traces. Its converse can fail.
[Try the four lamps 0, 3, 5, 6](https://zycxfyh.github.io/math-public/lights.html#trap).
No three force a fourth by the rule. Yet the constant in any real hyperplane
equation through them must vanish. The first three coefficients satisfy
$a+b=a+c=b+c=0$, hence $a=b=c=0$. The plane is $x_4=0$, which lights
all eight vertices from 0 to 7.

Among the 65,534 nonempty proper subsets, 602 obey the rectangle rule.
Of these, 536 occur as hyperplane traces. The 66 extra sets consist of
40 four-point, 16 five-point and 10 eight-point sets. We use this larger
candidate family when checking uniqueness.

## Why 18 puzzles?

The independent [real-trace enumeration](../cover_census.py) constructs
536 traces from determinants and intersections. Form their pairwise unions,
discarding single traces and targets that admit a disjoint pair. The remaining
4,080 targets are exactly the two-versus-three cases in the
[full minimum table](../COVERS.md#what-is-counted).
Permuting the four coordinates and flipping any subset of the bits gives
$24\cdot16=384$ symmetries. Each preserves rectangles and plane traces.
We keep the smallest mask in each orbit.

| Target lamps | Boards | Orbits | Shared lamps | Bonus pin sets per board |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 2,160 | 8 | 1 | 1 |
| 9 | 1,440 | 7 | 1 | 4 |
| 10 | 480 | 3 | 2 | 1 |

A solution means the two final **sets of lamps**, up to a colour swap.
Different equations, initial pins and move orders can give the same solution.
Every board has one final pair even among the 602 rectangle-closed sets.
The last column counts unordered pairs of pin sets that earn the bonus,
8,400 in total. Swapping colours gives 16,800 ordered positions.

[SeventhLight.lean](SeventhLight.lean) is an independent, AI-assisted
expository proof using only Lean 4.35.0 and `Init`. For each of the 18
explicit boards, `Certified` checks two integer equations with nonzero
normals on all 16 vertices, the exact union, proper subsets and nonempty
overlap. `Unique` quantifies over *arbitrary* rectangle-closed predicates
with that union. The macro supplies concrete corner implications to
`grind`. The kernel checks the equations, the individual coordinate sums
and the propositional argument. `closedOfSums` states the cancellation
step for functions preserving equal diagonal sums.

The orbit enumeration, transfer by symmetry, exhaustiveness over real
traces and counts of pin choices are separate from those 18 formal
statements. The original manuscript, extremal theorem, declaration inventory
and replay jobs are unchanged. No priority claim is made.

## Reproduce a move

From the repository root, Python 3.11+ and its standard library can replay a
downloaded `seventh-light/v1` record. The board is a four-digit hexadecimal
mask. The two pin lists use decimal labels. Extra keys, duplicates, wrong types
and altered results are rejected. A valid record can be unfinished.

```sh
python -B -m atlas.lights.puzzle list
python -B -m atlas.lights.puzzle play 0357 --a 2 4 6 --b 1 8 9
python -B -m atlas.lights.puzzle hint 0357 --a 2 4
python -B -m atlas.lights.puzzle verify lights.json
lean -DwarningAsError=true atlas/lights/SeventhLight.lean
python -B -m unittest atlas.tests.test_lights
node --test atlas/tests/lights.test.mjs
```

The [browser](engine.js) enumerates possible starts inside the current board
and fills corners using disjoint coordinate changes. [Python](puzzle.py)
groups diagonals by midpoint and computes bonus starts from the traces.
The [cross-check](../tests/lights.test.mjs) compares every closure and every
bonus start. A hint minimizes additions plus removals, so a colour change costs
two edits. Removing incorrect pins first keeps every edit legal. The tests
check the distance decrease on all 216,172 legal pin positions of the
representatives, including spills.

## Local tools

With the optional [MCP Python SDK](https://py.sdk.modelcontextprotocol.io/v2/)
(tested with `mcp==2.4.1`), set the working directory to this checkout
and use `python -B -m atlas.lights.server` as a local stdio command.
No key or hosted model is needed. All four tools are read-only.

| Call | Result |
| --- | --- |
| `catalog_lights()` | The 18 canonical codes, targets and orbit sizes. |
| `play_lights(board="0357", a=[2,4], b=[])` | The full position, missing or extra lamps and replay links. |
| `hint_lights(board="0357", a=[2,4], b=[])` | One edit and a link to the resulting position. |
| `verify_lights(receipt=…)` | A fresh check of JSON text, never a file path. |

Try *Give me just one hint. Keep the remaining pins hidden and link to
the new position.* Run `python -B -m atlas.lights.test_mcp` to exercise the
protocol with a deterministic client. It takes the hints, checks the 121
additions from empty boards, repairs a non-bonus solution, and sends eight
invalid inputs. This tests the tools, not a language model.

## 中文

**[在 GitHub 里玩第一题](PLAY.zh-CN.md)** · [挑战全部 18 题](https://zycxfyh.github.io/math-public/lights.zh.html) · [看第一题的两次补角](https://zycxfyh.github.io/math-public/lights.zh.html?mask=0357&a=0054&b=0302#why)

每种颜色最多放四枚钉子，每个目标灯最多一枚。矩形的三个角亮起同一种颜色，第四角也会自动亮起。最后只点亮金边灯就能通关。所有双色灯都没有插钉，可以额外加分。灯盘上的线只用来连接端点。判断矩形要看编号的四位二进制，按位相加，不进位。

第一题用青色点 2、4、6，用橙色点 1、8、9。两边都会补出 0。在全部 65,536 种顶点选择中，4,080 个目标能靠重叠把三个超平面减到两个。允许交换坐标轴和翻转坐标位，就只剩 18 类。每题最终两组灯的位置唯一，交换颜色算同一解。所有题合计有 8,400 种加分起手。

[Lean 附录](SeventhLight.lean)逐题检查 18 道代表题的两个整数系数方程、覆盖与重叠，并证明在补角规则下两组灯的位置唯一。分类、实超平面截集的完备性、对称性归并和起手数量另有推导与程序穷举。这份补充讲解独立于原论文证明。用[隐藏题](https://zycxfyh.github.io/math-public/lights.zh.html#trap)检查为什么单有补角规则还不够。

在仓库根目录用 `python -B -m atlas.lights.puzzle verify lights.json` 复算网页记录。安装上述可选 SDK 后，可将 `python -B -m atlas.lights.server` 设为本地 stdio 命令。把页面里的请求交给接入工具的助手，就能只获得一步提示与重放链接。
