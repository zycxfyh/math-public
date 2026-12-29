# Sharpened threshold for connected edge partitions

## Prior work and exact provenance

Jünger, Reinelt and Pulleyblank, *On partitioning the edges of graphs into
connected subgraphs*, J. Graph Theory 9 (1985), 539–549,
https://doi.org/10.1002/jgt.3190090416.

Barát, Blázsik, Máčajová and Mazák, arXiv:2612.40746v1 (24 Dec 2026),
Conjecture 1.1 and the 2-edge-connected cubic counterexamples:
https://arxiv.org/html/2612.40746v1#S1.
The 3-edge-connected conjecture was refuted for all s >= 53868 by the
27 Dec 2026 construction of Claude and Cinna Davis:
https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/proof/.
Farzan Ahmed Hossain contributed the full Lean proof with Claude Opus 5.6
in merged PR #3728, 28 Dec 2026:
https://github.com/1337isnot1337/solved-conjectures/pull/3728.

This derivative uses the exact MIT-licensed source tree at commit
27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16:
https://github.com/1337isnot1337/solved-conjectures/tree/27a25a7c8ba67ad65224e7c9cd0cb7f1d24b3b16/lean/Conjectures/ConnectedEdgePartitions.
All original definitions of graph partition, cubic graph, connectivity, and
the concrete skeleton are retained. The upstream LICENSE is reproduced
unchanged (Copyright (c) 2026 Repository contributors). The four upstream
modules Horton, Skeleton, EdgeGraph and Graph are byte-identical.
The changes to Blocks and the terminal module are isolated in PATCH.diff;
ThresholdAudit.lean is the new independent consumer.

## New result and exact scope

For every integer s >= 2008 there is a finite simple 3-connected,
3-edge-connected cubic graph having exactly 267s edges but no connected
s-partition, even with the smaller final part permitted by the original
definition. The actual graph construction remains that of the cited proof.
A stronger residue-dependent result holds:
- s = 0 modulo 3 and s >= 2010;
- s = 1 modulo 3 and s >= 1474;
- s = 2 modulo 3 and s >= 1742.

Relative to the previously stated sufficient threshold of 53868, the
uniform sufficient threshold is smaller by a factor of about 26.83
(96.27 percent reduction), while the edge count remains 267s. At s=1474
the construction has exactly 393558 edges. At s=2008 it has 536136 edges.
These are not claims of optimality, nor of the minimum s for which a
counterexample exists. No priority beyond this verified derivation is
claimed. The required lower residue guards are sufficient for this proof;
their failing controls do not rule out other constructions.

## Mathematical increment

Use the original proof's block set C, skeleton side A, and partition
ownership map. Suppose a collection P of parts uses non-port edges only
in a set S of blocks. At most 3|S| port edges are incident to blocks of S.
If a port edge to a block outside S belongs to one of these parts, its
port has no other edge of the same part at that port. Connectedness forces
the other endpoint in A to be a crossing vertex. The original zone
uniformity lemma and the existing link-existence lemma show that every
such crossing vertex has an actual link into S, in the same part.
The crossing-vertex set A0 thus has cardinality at most 3|S|, and at most
two of the three edges at each a in A0 can be outside S. Consequently
total selected port count t is at most 9|S|. This is the new
Setup.port_bound, proved using exact finite cardinalities.

For a nonempty proper component union S of the original links graph,
let t' count the complement's port edges. Both collections satisfy the
new inequality; t+t'=3n. All block deficits are at least 14, and
their total is s+3n. Thus the deficit of either union less its port
count is strictly positive; the two differences sum to s. Each difference
is divisible by s by the original part-size count, an impossibility.
This replaces the crude 3n bound of Claim 3. The same port bound with
S a singleton proves Claim 4: two distinct parts using all non-port
edges in one block would require 2s edges but have at most 2s-d+9,
strictly fewer than 2s. All other counting and connectivity arguments
are unchanged.

We keep the two hub sizes multiples of three and at most s-10. For
residues 0,1,2 of s, choose baseline deficits 18,14,16 respectively,
each congruent to 2s modulo three. With 134 blocks take 133 baseline
deficits and one final deficit s+402-133d0. This last deficit is at
least d0 exactly under the sufficient residue guards above. It is less
than s, and congruent to 2s modulo three. Balancing the two hub sizes
preserves their upper bound. These are the new exact arithmetic
lemmas Enough, deficit_spec, deficit_ge_base, deficit_sum, deficit_size
and rungs_small. For all s >= 2008 each residue guard holds.

## Verification boundary

The actual final theorem is
ConnectedEdgePartitions.exists_cubic_graph_without_partition_ge2008.
Lean also verifies the residue-dependent theorem
ConnectedEdgePartitions.exists_cubic_graph_without_partition,
with the predicate Enough. The prior Horton kernel certificates and
the original real 268-vertex skeleton obstruction are rechecked once
on the exact existing pin; no external theorem, SAT oracle, native_decide,
sorry or custom axiom is used. ThresholdAudit provides concrete native
instances at 1474, 1742, 2008, 2010; the negative controls only reject
the sufficient arithmetic guard at 1471, 1739 and 2007.

Theorems depend only on the standard Lean axioms or subsets thereof.
