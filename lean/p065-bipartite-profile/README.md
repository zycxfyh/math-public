# Balanced partitions of bipartite graphs for finite real powers

For all m ≥ 2 and finite real p ≥ 3 see the [three-part formula](THREEPOWER.md),
[Lean graph theorem](ProfilePowerGraph.lean) and [integer calculator](check_three.py).
The [additional checksum list](THREEPOWER-SHA256SUMS) includes all 62 source modules.

## Earlier releases

Exact native Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. This is the full exact source-only projection, including original pinned replay, source manifest and independent finite-DP comparison script. To prepare an exact Lake project in this directory:

```sh
lake update
lake exe cache get
export LEAN_BIN="$(elan which lean)"
export MATHLIB_PROJECT="$PWD"
bash replay.sh
```

The replay checks the exact native Lean and Mathlib pin and source manifest; historical native qualification is verified, not a fresh public checkout replay. The optional source script `node verify-profile.mjs` verifies a bounded exact-integer DP comparison, not the mathematical proof. See [scope and exact result](SCOPE.md), [verification](VERIFICATION.md) and [sanitized receipt](VERIFICATION.json).

## Analytic increment (20 native modules overall)

The original nine-module archive, source manifest and replay remain unmodified. After the exact base replay above, use the original incremental script:

```sh
bash ANALYTIC-REPLAY.sh
```

It verifies the nine prior source hashes and all original increment members, then compiles the eleven increment modules in the recorded order. [Analytic scope and proof](ANALYTIC-SCOPE.md), [sanitized increment qualification](ANALYTIC-VERIFICATION.json), [combined source manifest](COMBINED-SOURCE-SHA256SUMS). Read the original source and increment manifests separately for replay. No fresh public-checkout replay is claimed.

## Real-power increment (27 native modules overall)

Seven further modules prove the exact finite candidate formula and attained extremum for every real finite p>=1 in the bipartite class, with original native ell-p norm and exact positive-extremizer completeness. The original p=2 closed tripartition and part-number gap remain separate precise results. Given the exact original and analytic base replays above, use:

```sh
bash REALPOWER-REPLAY.sh
```

The original twenty source and object digests are preserved, and the seven new modules have their own exact original archive manifest and replay. [Real-power mathematical scope](REALPOWER-SCOPE.md), [sanitized qualification](REALPOWER-VERIFICATION.json), [combined source manifest](COMBINED-SOURCE-SHA256SUMS). For arbitrary real p the min/max comparisons in the finite formula are mathematical, not an executable comparison oracle; for positive integer p the natural-number computation has fully proved cast equivalence. No general triangle-free or infinity-norm theorem claimed here. Fresh public-checkout replay not performed.

## Saturation increment (35 native modules overall)

For the original finite bipartite balanced-partition problem, all real finite p>=1, m>=2, k>=1 with k>=m−2, the exact attained maximum is independent of k: it is the maximum over integer 0<=b<m of min(b w,F(b)), where w=(m−1)^p and F(b)=[b(m−b)]^p. The center ceiling F(floor(m/2)) holds in this saturated range exactly when F(floor(m/2))<=ceil(m/2)w; the same inequality suffices for every positive k. For m>=4 this is equivalent to the stated logarithmic threshold on p. For integer p>=1 a certified binary midpoint search gives the exact powered value using at most logarithmically many predicate evaluations (not a bit-complexity bound); arbitrary-real comparisons remain a mathematical finite formula. For fixed real p>=2, the explicit normalized powered bound 1−1/D<=C/((m−1)w)<=1 holds for integer D>=1 and m>=64D² in the saturated range. This is not a fixed-k limit or general triangle-free theorem.

Given the exact previous base replays, use `bash SATURATION-REPLAY.sh`. [Mathematical scope](SATURATION-SCOPE.md), [sanitized qualification](SATURATION-VERIFICATION.json), [combined source manifest](COMBINED-SOURCE-SHA256SUMS). No fresh public-checkout replay asserted.

## Fixed three-part high-power phase (43 proof modules, additional fresh audit source)

Fixed three-part bipartite problem (k=3), real finite p>=6. Let f(x)=[x(1−x)]^p, α=3^(1/p), σ=(9−3α)/(9−α), q=floor(m/4), T=3q. For smaller shore a<=T actual minimum equals min(rounded-three B(a), single S(a)). Endpoint and central cap gates ensure the exact global maximum on two adjacent crossing shores. The explicit sufficient large-m conditions m>=8, 1<=(1/4−σ/3)m, 5p/m<=f(σ)−2f(1/4) are nonvacuous for fixed p>=6 and give exact two-neighbor reduction and absolute normalized powered error |C/(m²)^p−f(σ)|<=3p/m, with the actual epsilon theorem. The exact m=24,p=6 central-shore minimum exceeds the two-neighbor outer candidate, so the finite gate is essential; this is not an assertion of that central shore’s global maximality. The result is not an optimal threshold in p, not all finite m, not general triangle-free, and not the same error bound for the unpowered norm.

Given the exact previous four base replays, use `bash K3SIX-REPLAY.sh`. It checks the complete final source archive manifest, compiles eight actual accepted modules, and checks the independent K3SixFreshAxiomAudit.lean without writing an object. The archived run-k3six.sh is historical host-specific provenance, and K3SIX-CANDIDATE-SHA256SUMS records pre-correction candidate hashes, not the replay manifest. Use only K3SIX-SHA256SUMS for final inputs. [Scope](K3SIX-SCOPE.md), [sanitized qualification](K3SIX-VERIFICATION.json), [combined 43-object source manifest](COMBINED-SOURCE-SHA256SUMS). No fresh public-checkout replay asserted.

## Exact cubic fixed-three central tail (52 proof modules, two fresh independent audit sources)

For the original finite bipartite balanced three-part problem at p=3, write F_m(x)=[x(m−x)]^3 and H_m=F_m(floor(m/4))+F_m(floor((floor(m/2)+1)/2)). The global attained powered maximum equals H_m for every even m>=2 and every m>=622; the attaining example is the central complete bipartite graph with shores m+floor(m/2) and 3m−(m+floor(m/2)). For m=621, K_{384,1479} instead has exact minimum over ALL balanced partitions equal to 753769761472512, strictly above H_621=753672797134000 (difference 96964338512). Thus the least uniform central-tail threshold is exactly 622. The later [three-part formula](THREEPOWER.md) determines all smaller odd cases and proves the global maximum at 621. The original norm is the cube root.

With the four prior stages and high-power stage exact accepted objects available, verify `sha256sum -c CUBIC-DEPENDENCIES-SHA256SUMS` and `sha256sum -c CUBIC-SHA256SUMS`, then `bash CUBIC-REPLAY.sh` with the pinned Lean and Mathlib dependency LEAN_PATH. Fresh CubicFreshAudit.lean is checked independently without an output object; historical CUBIC-CANDIDATE-SHA256SUMS is not the final replay manifest. [Scope](CUBIC-SCOPE.md), [qualification](CUBIC-VERIFICATION.json), [combined 52 proof-module source manifest](COMBINED-SOURCE-SHA256SUMS). For the full version use the group workflow linked above.

## General fixed k>=4 eventual extremal theorem

For fixed integer k>=4 and finite real p>=3, all sufficiently large m, the exact original bipartite graph maximum is attained by one of the two neighboring rounded-quota crossing shores. A cut chosen as the last crossing on the proved interval gives the exact powered cost; the native original finite graph theorem supplies all balanced partitions and actual attaining complete bipartite graph. With alpha=k^(1/p) and sigma=k(k-alpha)/(k^2-alpha), the normalized powered error is at most kp/m, and the unpowered norm divided by (km)^2 converges to sigma(1-sigma)/k^2. This is not unrestricted triangle-free; the prior paper reduces that case only for sufficiently large exponents with a k-dependent threshold, not proved <=3. No arbitrary-real executable comparison or optimal finite size cutoff claim. [Exact scope and replay](GENERALK-SCOPE.md). The actual accepted six earlier Phase helper sources are required by the true GeneralK import closure: SmallGap imports PhaseSupport and RoundedQuota imports PhaseLarge; PhaseLarge imports PhaseExact and PhaseRatio, Exact imports Grid, Grid imports Support and Center; all six reach the final theorem. They were kernel-checked individually with 12 directly printed standard-axiom reports, but their earlier k=3 eventual terminal was not checked and is absent. This package does not claim that terminal or replay it.

## All maximizing general-k shores

For fixed k>=4 and p>=3, all sufficiently large m and native balanced bipartite graphs, every complete-bipartite maximizing shore is exactly the last crossing j or cut=min(j+1,kq) with equal optimal powered value. The actual smaller shore b is in sigma*m-k < b <= sigma*m+1, and at least k*floor(u*m). Native necessary condition on an attaining arbitrary bipartite subgraph; complete-graph iff, not yet missing-edge sufficiency in this increment, no unrestricted triangle-free or optimal size threshold. [Exact scope](ARGMAX-SCOPE.md), [original native theorem](ProfileGeneralKArgmaxNative.lean), [fresh independent audit](IndependentGeneralKArgmaxAudit.lean), [qualification](ARGMAX-VERIFICATION.json). Six native modules and 20 independent reports; exact prior69 pairs.

## All original norm extremizers

For all k>=1,m>=2,p>=1 real finite, the positive original global bipartite norm extremizers are exactly complete bipartite graphs on a maximizing shore. For m=1 the global norm is zero and proper graphs can attain. For fixed k>=4,p>=3 and all sufficiently large m, every original attaining bipartite norm extremizer is complete with smaller shore j or cut and optimal score: an exact iff, extending the previous necessary-only subgraph condition. No unrestricted triangle-free or optimal size threshold. [Exact scope](ALLEXTREMA-SCOPE.md), [original native theorem](ProfileGeneralKAllExtremizers.lean), [fresh independent audit](IndependentGeneralKAllExtremizersAudit.lean), [qualification](ALLEXTREMA-VERIFICATION.json). Three native modules and eight independent reports; exact prior61 pairs.

## Exact low-real-power tripartition

For k=3, every real p in [1,2], every m>=2, h=floor(m/2), L=h(m-h), central minimum C is L^p for even m or h<=1 and otherwise min(L^p,(2h)^p+(L-2)^p). Even global maximum L^p; odd h<=10 global L^p, odd h>=69 central C attains global. Arbitrary odd m global exact max(C,H(m,p,h+1)) with H actual original-profile minimum. No simpler phase classification for h11..68, no threshold optimality or unrestricted triangle-free. Native original graph bound and attainment. [Exact scope](LOWPOWER-SCOPE.md), [original native theorem](ProfileLowPowerNative.lean), [fresh independent audit](IndependentLowPowerAudit.lean), [qualification](LOWPOWER-VERIFICATION.json). Six native proof modules plus one independent audit module, 59 actual reports, exact prior52 source/object pairs.

## Central even tripartition intermediate-power staircase

For k3, m=2h with h>=1, actual CENTRAL complete bipartite K_{3h,3h}, real p>=1, exact normalized central row has all minimizing smaller integer indices z classified by ordered adjacent thresholds theta_i∈(2,5/2), ties only adjacent at theta_i and unique off thresholds. For p>=5/2 balanced pair minimizes. Native original graphCost witness; h16,p9/4 unique normalized interior z=1, z0,z8 false. Not other shores, not arbitrary original partition minimizer classification, not triangle-free or an executable arbitrary-real oracle. [Exact scope](MIDDLEPOWER-SCOPE.md), [original native theorem](ProfileMiddlePowerNative.lean), [fresh independent audit](IndependentMiddlePowerAudit.lean), [qualification](MIDDLEPOWER-VERIFICATION.json). Six ordinary compiled modules plus one fresh checked no-object consumer, 17 direct compiled-audit and 46 fresh full-audit reports, exact prior21 source/object pairs.

## Intermediate real powers: global central extremizers

Fixed k=3, real p in [2,3], m even >=140 or m>=4000. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Exact native graph-cost and extremizer iff. Uniform sufficient thresholds, not optimal thresholds, no new odd staircase and no unrestricted triangle-free conclusion. [Exact scope](MIDDLEGLOBAL-SCOPE.md), [native theorem](ProfileMiddleGlobalNative.lean), [independent audit](IndependentMiddleGlobalAudit.lean), [verification](MIDDLEGLOBAL-VERIFICATION.json). Six accepted modules, 49 standard axioms reports, 27 exact old pairs.

## Intermediate real powers: tighter 74/1205 sufficient thresholds

Fixed k=3, real p in [2,3], m even >=74 or m>=1205. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Sharpened normalized rounding error 26/(3m^2) and odd penalty 2/m against the prior certified gap 1/600. Uniform sufficient thresholds, not optimal thresholds or unrestricted triangle-free conclusion. [Exact scope](MIDDLESTAGE1-SCOPE.md), [native theorem](ProfileMiddleGlobalTightNative.lean), [independent audit](IndependentMiddleGlobalTightAudit.lean), [verification](MIDDLESTAGE1-VERIFICATION.json). Four accepted modules, 22 standard axiom reports, 33 exact old pairs.

## Intermediate real powers: tighter 60/805 sufficient thresholds

Fixed k=3, real p in [2,3], m even >=60 or m>=805. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Certified continuous gap 1/400 combines low Bernoulli and wider high-power ratio, with Stage I derivative rounding 26/(3m^2) and odd penalty 2/m. Uniform sufficient thresholds, not optimality or unrestricted triangle-free. [Exact scope](MIDDLESTAGE2-SCOPE.md), [native theorem](ProfileMiddleGlobalSharpNative.lean), [independent audit](IndependentMiddleGlobalSharpAudit.lean), [verification](MIDDLESTAGE2-VERIFICATION.json). Four accepted modules, 26 standard axiom reports, 49 exact old pairs.

## Intermediate real powers: tighter 60/693 sufficient thresholds

Fixed k=3, real p in [2,3], m even >=60 or m>=693. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Certified global derivative <=55/16 reduces odd penalty to 55/(32m), retaining gap 1/400 and normalized rounding 26/(3m^2). Uniform sufficient thresholds, not optimality or unrestricted triangle-free. [Exact scope](MIDDLEODD693-SCOPE.md), [native theorem](ProfileMiddleGlobalOdd693Native.lean), [independent audit](IndependentMiddleGlobalOdd693Audit.lean), [verification](MIDDLEODD693-VERIFICATION.json). Three accepted modules, 15 standard axiom reports, 53 exact old pairs.

## All smaller inner shores: exact exponent staircase

For fixed k=3 and complete bipartite smaller shore a=m+b, 0<b and 2b<=m, real p>=1, exact powered minimum and native attainment/universal balanced-partition lower bound iff the normalized slot z<=floor(b/2) satisfies the strictly ordered exponent staircase condition. Adjacent unique thresholds in (1,P), P=1+b(2m-b)/(2(m-b)^2)<=5/2, exact adjacent ties and unique off-threshold slot; scalar sign equivalences for p>0 but original graph uses p>=1. For odd center m=2h+1,b=h,h>=2, first threshold<2 and subsequent thresholds>2; m17,b8,p9/4 unique interior z3 and m9,b4,p2 exact min388, b0 pure cost0. This classifies normalized minimizers of the value, not by itself all quota vectors or all shores/global arbitrary-graph threshold. [Exact scope](INNERSHORE-SCOPE.md), [native theorem](ProfileInnerPowerNative.lean), [independent audit](IndependentInnerPowerAudit.lean), [verification](INNERSHORE-VERIFICATION.json).

## All ordinary minimizing quotas on inner shores

For real p>=1 and any positive finite k,m, ordinary (cost-only) minima satisfy low-or-whole-complement-low orientation, low residual mass <m, full quota count floor(a/m) in that orientation; no lex squares-maximal tiebreak needed. For k=3 complete bipartite smaller shore a=m+b, 0<b and 2b<=m, every actual balanced partition is a global powered-cost minimizer iff its smaller-shore counts permute (m,z,b-z) for a normalized staircase-minimizing slot z, or exactly m=2b its whole complement has that shape. The b=0 pure case also verified. m4,b2 at the exact adjacent threshold has actual ordinary ties (4,0,2), (4,1,1), (0,3,3); the middle vector fails the former squares-maximal lex predicate. m17,b8,p9/4 actual odd minimum (17,3,5); rejects (17,4,4) and (0,14,11). This is all original assignments via actual leftCount, not a count of vertex-labelled partitions, arbitrary proper-subgraph minima, or unrestricted triangle-free result. [Exact scope](INNERQUOTA-SCOPE.md), [native theorem](ProfileInnerAllQuotas.lean), [independent audit](IndependentInnerAllQuotaAudit.lean), [verification](INNERQUOTA-VERIFICATION.json).

## All ordinary minimizing fixed-shore quotas

Original fixed-shore complete bipartite graph with arbitrary natural k, m>0, real p>=1 and actual balanced partitions: each ordinary powered-cost minimizer is characterized iff its actual left-count vector or whole complement realizes a row attaining the existing true finite minimumValue. In the low orientation, all entries may be m, or there are floor(a/m) full quotas, one distinguished low value z, and the remaining low entries differ by at most one, with exactly specified multiplicity e of d+1 and old rowOK. All tied ordinary rows allowed, no squares-maximal lexicographic restriction. Exact control k=4,m=7,a=4,p=2 has distinct (1,1,1,1),(4,0,0,0) ordinary minima at 144, first violates older lex predicate; (0,2,2,0) rejected for all real p>=1. This does not classify non-complete bipartite graph assignments, unrestricted triangle-free cases or a new asymptotic cutoff. [Scope](ALLORDINARYROWS-SCOPE.md), [native theorem](ProfileAllOrdinaryRows.lean), [independent audit](IndependentAllOrdinaryRowsAudit.lean), [verification](ALLORDINARYROWS-VERIFICATION.json).

## All ordinary minimizing outer shores for general k and p

For each natural k>=4 and real p>=3 there is N>=2 such that, for every m>=N and a<=km with b=min(a,km-a)<=m, the original fixed-shore complete bipartite minimumValue equals min(generalBalancedScore(p,m,k,b), F(m,p,b)). An actual balanced partition minimizes ordinary graphCost iff the actual smaller-shore count vector (left counts or their whole complement) is rounded with balanced score <= singleton score, or singleton with singleton score <= balanced score. Both shapes qualify at equality. This includes zero/full endpoints and exact whole-shore complement symmetry. Native control k=8,m=31,a=24,p=3 has exact tie cost 4741632 and both minimizing original assignments; k=4,m=28,a=21,p=3 has singleton optimum 3176523 and excludes the primary (7,7,7,0) shape. The sufficient eventual range is not claimed optimal, and neither inner shores, arbitrary proper subgraphs, nor unrestricted triangle-free graphs are newly classified. [Scope](ALLOUTERORDINARY-SCOPE.md), [native theorem](ProfileOuterSymmetric.lean), [independent audit](IndependentOuterOrdinaryAudit.lean), [verification](ALLOUTERORDINARY-VERIFICATION.json).

## Every fixed complete-bipartite shore at p>=5/2 (no size cutoff)

For fixed complete bipartite shores a and km-a, k>=3, m>0, real p>=5/2 and a<=km, the native theorem gives the exact ordinary minimum and every minimizing labeled balanced partition, with no size cutoff. Pure profiles when a is a multiple of m; outer rounded or singleton profiles by the two scores; interior profiles are two lifted rounded forms related by whole-shore complement, both on ties. This is not a global shore maximum, a universal sharp lower exponent, or unrestricted triangle-free theorem. The p=2 control from the earlier exact proof rules out extension of this particular formula to all p>=2. [Scope](ALL-SHORE-FIVE-HALVES-SCOPE.md), [original theorem](ProfileAllShoreProfiles.lean), [independent audit](IndependentAllShoreFiveHalvesAudit.lean), [verification](ALL-SHORE-FIVE-HALVES-VERIFICATION.json). Five accepted modules, 30 fresh standard-axiom/subset reports, 83 restored exact pairs. Replay the increment only with the exact prior objects and matching Lean/Mathlib environment using ALL-SHORE-FIVE-HALVES-REPLAY.sh.

## Sharp uniform exponent for the exact all-shore formula

For each fixed real p>=1, the exact allShoreScore identity for every k>=3,m>0,a<=km on the fixed complete bipartite graph is valid iff p>=5/2. For every fixed p below 5/2 there is N>=2 so every n>=N admits a cheaper actual balanced partition of K_{6n,6n} into three parts of size 4n with quotas (4n,n-1,n+1). The native controls at p=2 have actual cost 274 versus score 288, at p=1 cost 22 versus 24, and the universal p=5/2 boundary is verified. This is the sharp uniform exponent for this specific all-shore formula; not a global graph maximum, threshold for other algorithms, or unrestricted triangle-free result. [Scope](FIVE-HALVES-SHARP-SCOPE.md), [original theorem](ProfileFiveHalvesSharp.lean), [independent audit](IndependentFiveHalvesSharpAudit.lean), [verification](FIVE-HALVES-SHARP-VERIFICATION.json). Two accepted modules, 13 fresh standard-axiom reports, exact 88 prior pairs unchanged. Replay only with the matching pinned environment and prior objects using FIVE-HALVES-SHARP-REPLAY.sh.

## All-size global shore argmax (subsequent source)

For every k>=3, m>=2, and real p>=5/2, the exact maximum of the minimum balanced-partition powered cost over complete bipartite shores is positive and attained among at most k smaller-shore candidates. Native crossing search and exact score comparison retain all ties. Original represented bipartite graph extremizers are exactly the complete graphs at these maximizing shores; for m=1 every subgraph has zero cost. The counted midpoint tests plus two comparisons per candidate are bounded by floor(k/2)*d+2k when m<=2^d. This is an exact arithmetic/comparison model, not bit complexity or executable arbitrary-real computation; it does not prove an unrestricted triangle-free theorem. [Scope](ALL-SHORE-ARGMAX-SCOPE.md), [terminal](ProfileAllShoreArgmax.lean), [independent import](IndependentAllShoreArgmaxAudit.lean), [qualification](ALL-SHORE-ARGMAX-VERIFICATION.json).

## All-exponent global shore argmax (subsequent source)

For every k>=3, m>=2, and real p>=1, exact native global shore extrema and all ties are located among at most k smaller-shore candidates using the existing one-exception row-list minima, not arbitrary constrained-low vectors or the sharper explicit rounded scores below 5/2. All original represented finite bipartite graph extremizers are exactly the complete graphs at these maximizing shores. The allocated exact-real comparison bound is (2*floor(m/2)+5)*(floor(k/2)*d+k) for m<=2^d, not measured time, traced List.min? comparisons, bit complexity or executable arbitrary-real arithmetic; the faster p>=5/2 theorem remains. At m=1 the objective is zero (earlier result). No unrestricted triangle-free theorem. [Scope](ALL-EXPONENT-ARGMAX-SCOPE.md), [terminal](ProfileRowArgmax.lean), [independent import](IndependentRowArgmaxAudit.lean), [qualification](ALL-EXPONENT-ARGMAX-VERIFICATION.json).

## Finite cut-defect conditional exclusion (subsequent source)

For arbitrary finite simple graphs on two nonempty shores, and real p>=1, an actual balanced cyclic-shift assignment has powered cost at most (1-D/(ab))C+p*choose(m,2)^(p-1)*E, where D is missing cross edges, E is actual unordered same-shore edges, C is complete-cut cost. The strict guard p*choose(m,2)^(p-1)*E < DB/(ab) and C<=B gives strict improvement of powered and reciprocal-power cost, including below the existing bipartite maximum when its native hypotheses hold. The 18-vertex non-bipartite triangle-free example and a true countercontrol reject omitting the same-shore penalty. This is a sufficient finite local exclusion, not the full triangle-free conjecture or necessary optimal-cut condition. Prior Li et al. Sec. 7.2 random quota averaging and asymptotic stability are credited; optional eq.20 bridge absent. v0.9 unchanged. [Scope](CUT-DEFECT-SCOPE.md), [terminal](ProfileCutDefectNative.lean), [independent audit](IndependentCutDefectAudit.lean), [qualification](CUT-DEFECT-VERIFICATION.json).

## Sparse-cut vertex-cover strengthening (subsequent source)

For an arbitrary finite triangle-free graph on two nonempty shores, missing cross pairs D and same-shore unordered edges E, the accepted native cover bound is floor(D/b)+floor(D/a), without a local cut assumption. If the native own degree is at most cross degree and D<(d+1)^2, then E<=d(floor(D/b)+floor(D/a)) and abE<=Dd(a+b). D<min(a,b) excludes same-shore edges; D=0 gives the complete cut. For m>=2,p>=1,0<a<km, existing maximumValue B and stated local guard, the strict floor bound, or simpler guard p*choose(m,2)^(p-1)*d*km<B when D>0, yields an actual balanced assignment strictly below B and its norm. Li et al. Section 7.2 Eq.20 and prior random quotas are credited. The negative alternate-cut K3,3 shows local guard essential; positive cover and arithmetic controls do not assert a 210-vertex construction or value B=1225. Neither the global conjecture nor existence of a qualifying cut is established. Earlier v0.9 unchanged. [Scope](SPARSE-CUT-SCOPE.md), [terminal](ProfileSparseCutTerminal.lean), [independent audit](IndependentSparseCutAudit.lean), [qualification](SPARSE-CUT-VERIFICATION.json).
