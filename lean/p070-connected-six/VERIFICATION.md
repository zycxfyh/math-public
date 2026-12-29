# Native qualification and exact scope

Nine actual accepted native modules, 35 standard-three-axiom or subset reports including nine fresh independent declarations, five negative controls and a positive native K3,3 example. Actual accepted compilation 24.737 s, sampled peak RSS 2,070,355,968 bytes; 15 diagnostic red attempts (48.268 s) retained only in private archives. No old proof rebuilt. Two missing exact official Mathlib cache files were obtained in the original qualification, not an alternative dependency pin. Raw logs and compiled objects are not republished. No second kernel or fresh public checkout replay claimed.

## Exact original scope

# Converse for the Section 6 connected six-edge-partition construction

Original source: János Barát, Zoltán L. Blázsik, Edita Máčajová and Ján Mazák,
*Simple cubic graphs without connected s-partitions*, arXiv:2612.40746v1,
24 December 2026, Section 6 (especially Lemmas 6.1–6.2, Corollary 6.3).
https://arxiv.org/html/2612.40746v1#S6

The replacement for each skeleton edge has two terminals and two parallel
copies of K3,3 minus a distinguished edge, attached to those terminals by
their former degree-two endpoints. It has fourteen internal vertices,
twenty internal edges and two new attachment edges. Existing work proves a
necessary condition: if this inflated graph admits a 6-partition then its
cubic skeleton is bipartite (Lemma 6.2).

New sufficient direction: every finite cubic bipartite skeleton admits a
connected 6-partition of the exact replacement graph. This is verified in
Lean, using Mathlib's native simple graphs, native edge sets and line-graph
connectedness. Given the bipartition, a cubic regular incidence presentation
has a perfect matching by Hall's theorem: the three ports over a vertex
subset inject into the three ports over its neighbor set. Counting and
Hall give a bijective neighbor matching. The ports are rearranged to place
matching edges at index zero. At such edges the terminal fragment sizes
are (3,5); at all other edges they are (0,2). Explicit local tables cover
all twenty-two native edge identifiers per replacement exactly once.
At each left vertex, three attachment edges and its matching fragment
form one six-edge group. At each right vertex, the matching attachment
and its five-edge fragment form one group; the two remaining attachments
and two two-edge fragments form the other. The leftover groups lie within
the replacement blocks. Every group has an explicit consecutive
edge-intersection chain. Consequently every six-edge group is connected,
and their bijective indexing yields both disjointness and complete coverage.

Final verified declarations:
* ConnectedSix.cubic_incidence_converse: arbitrary finite edge incidence
  sets with exactly three left and three right port incidences per vertex;
  no perfect matching, connectedness, or simple skeleton assumption.
* ConnectedSix.original_bipartite_cubic_converse: arbitrary finite native
  simple graph with a proper Boolean two-colouring and every degree three.
* ConnectedSix.bipartite_cubic_inflation: the same sufficient result using
  native Mathlib SimpleGraph.IsBipartite.
* ConnectedSix.orientedEdgeEquiv and splitVertex: the oriented edge and
  split-colour vertex label sets are equivalent to the original native
  edge and vertex sets. flip_vertex_involution and flip_edge_cover certify
  local symmetry under reversal of both terminals.
* ConnectedSix.k33_partition: native simple K3,3 skeleton positive control.
* ConnectedSix.reject_one_edge: a native one-edge graph cannot have a
  six-edge partition. Other exact controls reject a duplicated edge table,
  disconnected local pair, 2-colouring K3, and degree-three condition on K2.

The new sufficient direction is kernel verified; the converse necessity
is a cited prior mathematical result and has NOT been reproduced in this
Lean development. Together they give an exact mathematical characterization
of this replacement family, not a solution of the general conjecture
about all 3-edge-connected graphs. The family has two-edge cuts.
The original paper's broader question has since received a claimed
counterexample construction for every s >= 53868, with reported Lean
formalization by Farzan Ahmed Hossain; this work does not independently
replay that proof. Source: https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/
(accessed 29 December 2026). No priority is claimed for the new converse;
a targeted search did not identify its previous explicit statement.

## Archive identity (SHA-256)

- Source-only archive: `b78cb209ffcff8f2b3db145327ca98a85762fc0f615dcbe440a858fd804d1922`; manifest `c78e272386b650f06c30c1639ddb22c6ed9148738ea2cb9a24cb2bac61d2ba4f` (13 entries).
- Full verified archive: `3ddc8be75302d9955c3c8d7b37a84568c114174f77491a7634b58d60a928647b`; manifest `df946f68b022fada71467d53412b0f43aafc4739566d804e56bdcfe462668f94` (72 entries).
- Actual original receipt: `b215e9111848eb63a213d661f7ed52d9b3da4174b580afc8ca93440780e98709`.
- Fresh independent audit log: `1cab6c2923f23dd58424638983701fc7fc65694dccca7949724bc5913216baed`.
- Native final source: `2c2f60a3e2dbb68464b0789e663a939b5ceb7387014e84d070b052ad0cf38bce`; qualified object `82a8dd8b2e8a4f24706abbb3698f450ba3338a6024c261a939bc25995177b6f8`.

All original manifests, CRC checks, exact source/object and accepted log hashes were checked on delivery, all nine source bytes match both archives.
