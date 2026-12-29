# Connected edge partitions from size 646

For every integer $s\ge 646$ there is a finite simple cubic graph that is
both 3-vertex-connected and 3-edge-connected and has no connected
$s$-partition. Here the parts are connected subgraphs whose edge sets
partition the edges. All parts have $s$ edges, except that the last
may have between one and $s$ edges. The constructed edge count is a
multiple of $s$, so even that last part would have to be full.

## Choose a skeleton by residue

| $s\bmod 3$ | First covered $s$ | Skeleton vertices | Graph edges | First covered $s\ge646$ |
|---|---:|---:|---:|---:|
| 0 | 648 | 216 | $215s$ | 648 |
| 1 | 550 | 220 | $219s$ | 646 |
| 2 | 440 | 220 | $219s$ | 647 |

In residue zero use the [216-vertex construction](../threshold648-mod3/README.md).
In the other two residues use the [220-vertex construction](README.md).
The second construction also covers residue zero starting at 660 and gives
a uniform $219s$ edge count from 658. The new assertion permits the edge
count to vary. A uniform $215s$ would violate the cubic degree sum
$3|V|=2|E|$ when $3$ does not divide $s$.

The uncovered residue-zero size 645 shows that 646 is the first uniform
tail of **these guards**. The existence of other constructions at 645
and the optimal threshold remain open here. No priority claim is made.

## Proof and checks

* [Combined646.lean](Combined646.lean) proves the guard equivalence, its
  exact tail, the residue-specific theorem, the uniform statement and
  the failure of the universal 3-edge-connected graph assertion for each
  $s\ge646$. Both branches use the same graph and partition predicates.
* [Audit646.lean](Audit646.lean) writes the connected edge sets, disjointness,
  cover and last-part condition out explicitly. It checks sizes 645 to
  648 and the divisibility obstruction to using 215 in every residue.
* [derive646.py](derive646.py) checks seven byte-identical shared modules,
  the original partition definitions and the source hashes in both prior
  trees. It derives [ZeroSkeleton](ZeroSkeleton.lean),
  [ZeroExcluded](ZeroExcluded.lean), [ZeroObstruction](ZeroObstruction.lean)
  and [ZeroGraph](ZeroGraph.lean) in the `ModZero` namespace, sharing the
  general graph and counting lemmas. The import of the 220-vertex proof
  supplies the common predicates. Historical source files are unchanged.

The [original MIT license](LICENSE) applies to the derived source.
Credit for the underlying construction goes to Davis/Claude and for the
original Lean proof to Hossain/Claude. See the
[provenance record](../threshold802/prior2008-UPSTREAM_PROVENANCE.md)
and the two releases linked above.

## Reproduction

The [GitHub workflow](../../../.github/workflows/lean.yml) accepts the group
`p070-connected-six/threshold658`. It checks the nested tree, including the
six additional sources, and exports the catalogue declarations and their
dependencies for LeanChecker. The eight new declarations alone produced
a 57,828,437-byte export accepted by the Lean kernel. The boundary check
uses no axioms. The divisibility check uses `propext` and `Quot.sound`.
The other six use those two and `Classical.choice`. The combined export
also includes the earlier three catalogue declarations and can differ in size.

For a source-only check from this directory run `python3 derive646.py`,
`sha256sum -c SOURCE-SHA256SUMS.txt` and `sha256sum -c MIXED-SHA256SUMS`.
The optional `--write` flag regenerates just the four derived sources.
For a manual Lean build in a clean Linux checkout with the pinned
dependencies, run `lake exe cache get` and `bash replay-646.sh`. This
compiles the source chain. The separate kernel export check runs in CI.
