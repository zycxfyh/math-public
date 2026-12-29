# Three equal parts for every real power at least three

Let $m\ge2$ be an integer and $p\ge3$ a finite real number. Partition
a bipartite graph on $3m$ vertices into three sets of size $m$. If the
sets induce $e_1,e_2,e_3$ edges, minimize the **powered cost**
$e_1^p+e_2^p+e_3^p$. Taking the $p$-th root gives the norm in the
original problem.

The result gives the minimum for **every complete bipartite graph** and
the largest possible minimum over **all bipartite graphs**. It applies
at every permitted size, including odd $m$ below the cubic central tail.

## Minimum for a fixed pair of shores

Write $b=\min(a,3m-a)$ for the smaller shore of $K_{a,3m-a}$.
Use the functions

$$
F(x)=[x(m-x)]^p,\qquad
B(b)=(3-e)F(d)+eF(d+1),\qquad b=3d+e,\quad 0\le e<3.
$$

The minimum powered cost is

$$
M(b)=
\begin{cases}
\min\{B(b),F(b)\} & 0\le b\le m,\\
F(\lfloor (b-m)/2\rfloor)+F(\lceil (b-m)/2\rceil) & m<b\le\lfloor 3m/2\rfloor.
\end{cases}
$$

At $b=m$ both descriptions give zero. In the first range compare a
rounded three-way split with placing the whole smaller shore in one
part. In the second range fill one part with $m$ vertices from that
shore and split the remaining $b-m$ as evenly as possible.

## Maximum and a short certificate

Set $h=\lfloor m/2\rfloor$. Choose any integer $j$ satisfying

$$
h\le j<m,\qquad B(j)\le F(j),\qquad F(j+1)\le B(j+1).
$$

Such a $j$ always exists. The maximum of the minimum powered cost is

$$
C=\max\{F(\lfloor h/2\rfloor)+F(\lceil h/2\rceil),\ B(j),\ F(j+1)\}.
$$

The maximum of the minimum norm is $C^{1/p}$. One of the complete
bipartite graphs with smaller shore $m+h$, $j$ or $j+1$ attains it.
A tie may give several witnesses. This list provides a witness without
claiming to list every maximizing shore.

The rounded score is nondecreasing up to $m$, while the single-quota
score is nonincreasing from $h$. Hence $B(i)\le F(i)$ persists to the
left on this interval. The two adjacent tests certify the whole outer
range. Bisection uses $O(\log m)$ comparisons given exact comparison of
the scores. The cost per comparison depends on the arithmetic. Arbitrary
real powers are treated mathematically in Lean.

| $p$ | $m$ | $j$ | Center | $B(j)$ | $F(j+1)$ | One attaining shore |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 1 | 1 | 1 | 0 | 1 |
| 3 | 621 | 383 | 753672797134000 | 749515068429000 | 753769761472512 | 384 |
| 3 | 622 | 384 | 763444756676161 | 758458827669504 | 759673936531125 | 933 |

At $m=621$ the outer value exceeds the center by exactly 96,964,338,512.
The [earlier cubic result](CUBIC-SCOPE.md) identifies 622 as the least
uniform starting size for central dominance. The new formula also
determines the maximum in every earlier exceptional case.

## Why the formula holds

1. **Lift the pair estimate.** When two nonnegative integer quotas sum
   to at most $m/2$, rounding their split to halves does not increase
   their cubic cost by [the cubic pair inequality](ProfileCubicPair.lean).
   Let $A\le B$ be the old costs and $U,V$ the new ones, with
   $A\le U\le B$ and $U+V\le A+B$. The pair $U,A+B-U$ consists of
   complementary convex combinations of $A,B$. Applying convexity and
   monotonicity of $t^{p/3}$ on nonnegative reals gives the
   [pair inequality at exponent p](ProfilePowerPair.lean).
2. **Reduce triples.** Sort the quotas $x\le y\le z$ of sum $b\le m$.
   If $b+z\ge m$, then $z(m-z)\ge b(m-b)$, so the largest term
   already costs at least $F(b)$. Otherwise
   $2(x+z)\le b+z\le m$. Equalizing $x,z$ strictly reduces the
   spread unless the three entries already differ by at most one.
   The maximum entry cannot grow. [Induction on the spread](ProfilePowerTriple.lean)
   gives the rounded lower bound in this case.
3. **Return to graphs.** The [outer proof](ProfilePowerOuter.lean)
   realizes the better of the two profiles. The [central proof](ProfilePowerCentral.lean)
   trims complementary residuals and applies the pair inequality to
   the existing exact quota characterization. [Shore symmetry](ProfilePowerMinimum.lean)
   covers the two orders of the shores. The [crossing proof](ProfilePowerMaximum.lean)
   compares the three candidates. The [graph theorem](ProfilePowerGraph.lean)
   supplies balanced partitions, a bound on every bipartite subgraph
   of a complete bipartite graph, and a complete bipartite graph attaining
   the bound.

## Checks and reproduction

[ProfilePowerAudit.lean](ProfilePowerAudit.lean) checks the three-floor
version of the rounded formula, $m=2$ for all $p\ge3$ and the exact
cubic results at 621 and 622. Lean 4.35.0 with the pinned Mathlib
compiled all eight new modules. The 22 new declarations and their
dependencies produced a 171,080,636-byte export accepted by the Lean
kernel. Their axiom reports are exactly `propext`, `Classical.choice`
and `Quot.sound`.

Run the [GitHub workflow](../../.github/workflows/lean.yml) with group
`p065-bipartite-profile` for the full catalogue and LeanChecker replay.
The combined export includes earlier results as well. For a manual build
in a clean Linux checkout, use `lake update`, `lake exe cache get` and
`bash THREEPOWER-REPLAY.sh` from this directory. The script checks the
[combined source digests](THREEPOWER-SHA256SUMS) and uses the
[dependency order](THREEPOWER-ORDER.txt).

The optional [integer calculator](check_three.py) prints a crossing
certificate. Add `--check` for an independent quadratic min-plus
calculation of the minimum at every shore size. For example, run
`python3 check_three.py 621 3 --check`. The calculator uses integers
throughout. Its tests supplement the proof for real powers.

The graph class here is bipartite. The general triangle-free problem,
the infinity norm and a comparable three-candidate formula for
$1\le p<3$ are outside this statement.
