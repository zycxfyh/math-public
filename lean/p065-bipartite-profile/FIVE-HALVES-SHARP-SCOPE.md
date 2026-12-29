# Sharp uniform exponent threshold for the all-shore score

Li, Li, Wang and Wang, arXiv:2612.40887v1, Problem 1.5. This is a theorem
about the particular exact all-shore score of the preceding formalization,
for balanced partitions of complete bipartite graphs. It is not a solution
for all triangle-free graphs or an optimality threshold for other algorithms.

For each real exponent p >= 1, the identity
`minimumValue p k m a = some (allShoreScore p k m a)`
holds for every integer k >= 3, m >= 1 and a <= k*m if and only if
p >= 5/2. The right-to-left direction imports the preceding verified
all-shore theorem without recomputation.

For every fixed 1 <= p < 5/2 there exists N >= 2 such that for every
integer n >= N the actual balanced-partition problem on K_{6n,6n},
with three parts of size 4n, has a partition strictly cheaper than
the formula. Its quotas (4n,n-1,n+1) are feasible. The predicted
central score is 2 F(4n,p,n); the cheaper quotas cost
F(4n,p,n-1)+F(4n,p,n+1). Here F(m,p,x)=[x(m-x)]^p.

The proof specializes the previously verified derivative-ratio identity
to A=1. Its ratio is (9-u^2)/(2(3+u^2)); it exceeds p-1
if (2p-1)u^2 < 15-6p. On the last inward step the MVT has
0<u<1/n. Thus taking (2p-1)<(15-6p)n^2 suffices for a positive
inward step. The previous exact native quota-to-graph witness and
minimum lower bound yield a strict counterexample. This is for every
fixed lower exponent and all sufficiently large n, not a threshold
uniform in p approaching 5/2. No new continuous second derivative or
computer search is required.

The fresh independent audit checks exact original graph cost 274 and
formula 288 at p=2, k=3,m=8,a=12; costs 22 versus 24 at p=1;
eventual failure at p=2; the universal boundary p=5/2; and a strict
negative inward step at the boundary. The p=2 universal formula is
explicitly rejected. All 13 independent axiom reports use only
propext, Classical.choice, Quot.sound.

Pin: Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The earlier all-shore-five-halves verified archive and its exact
source/object closure are consumed; no previous module is rebuilt.
Other previously known k=3 p>=3 finite results and the original paper's
large-p triangle-free reduction remain separate.
