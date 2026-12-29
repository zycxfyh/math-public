# Balanced partitions of bipartite graphs for finite real powers

## Exact three-part formula for every real p ≥ 3

On 3m vertices with m ≥ 2, the minimum powered cost for a complete
bipartite graph depends on its smaller shore b. For b ≤ m take the
better of the rounded three-way split and a single nonzero quota.
For b > m fill one part and split the remaining b−m in halves with
integer rounding. The global maximum over bipartite graphs is attained
at the center or one of the two adjacent crossing shores. The result
includes all odd sizes below 622.

See the [formula and proof](../../lean/p065-bipartite-profile/THREEPOWER.md),
[norm theorem and witnesses](../../lean/p065-bipartite-profile/ProfilePowerGraph.lean)
and [boundary checks](../../lean/p065-bipartite-profile/ProfilePowerAudit.lean).

## Original squared norm result

For every positive k,m, the extremal squared ell-two minimum over bipartite graphs on n=km vertices is obtained by a complete bipartite graph. We give a finite exact one-exception quota formula for each shore size and an executable maximum over all shore sizes. For a shore of size a, choose an optimal allocation with a tie-break maximizing sum of squared quotas. Exchange and complementation arguments yield a low orientation with r=floor(a/m) full bins, one exceptional quota z and k-r-1 residual quotas taking at most two consecutive values. Their total and division remainders determine the candidate formula. Enumerating both shores gives at most 2(floor(m/2)+2) values per shore. Native finite-map quota realization and unordered induced edge-set equivalence instantiate all candidates in actual balanced graph partitions.

This gives exact finite p=2 on the bipartite class, with all positive k,m (the original problem asks k>=2). It is a restricted answer to Li, Li, Wang and Wang, [arXiv:2612.40887v1 Problem 1.5](https://arxiv.org/html/2612.40887v1#S1.Thmthm5); compare their sufficiently-large-p reduction and Wu's earlier [bisection results](https://arxiv.org/html/2610.25902v1). This first result concerns p=2. The later real-power results also concern the bipartite class. No general triangle-free result or priority claim is made. The exact squared integer minimum c corresponds to original ell-two norm sqrt(c).

[Exact native bipartite theorem](../../lean/p065-bipartite-profile/ProfileBipartite.lean), [native complete-graph minimum and executable maximum](../../lean/p065-bipartite-profile/ProfileAlgorithm.lean), [independent native audit](../../lean/p065-bipartite-profile/IndependentAudit.lean), [detailed mathematical scope](../../lean/p065-bipartite-profile/SCOPE.md), [qualification](../../lean/p065-bipartite-profile/VERIFICATION.md), [replay](../../lean/p065-bipartite-profile/README.md).

- [Exact squared ell-two balanced-partition extrema for finite bipartite graphs, v0.1 (PDF)](v0.1/paper.pdf); [version and sources](v0.1/VERSION.md).

The analytic increment proves the closed tripartition maximum for every part size, exact complete-bipartite shore extrema (positive case), and all-k comparison at fixed part size: for k>=4 the squared maximum is strictly below the tripartition value precisely at m=6 or m>=8. [Native tripartition/extremizers](../../lean/p065-bipartite-profile/ProfileExtremizers.lean), [native gap theorem](../../lean/p065-bipartite-profile/ProfileGapExact.lean), [increment scope](../../lean/p065-bipartite-profile/ANALYTIC-SCOPE.md).

- [Exact squared ell-two balanced-partition extrema for finite bipartite graphs, v0.2 (PDF)](v0.2/paper.pdf); [version and sources](v0.2/VERSION.md).

A further exact native [real-power increment](../../lean/p065-bipartite-profile/REALPOWER-SCOPE.md) gives the attained original finite ell-p norm extremum for every real p>=1 on all bipartite graphs of order km, and positive-extremum completeness. It uses exact finite one-exception quota minimization with the candidate-count bound, not executable exact comparisons of arbitrary reals. Positive-integer powers are executable and proved cast-equivalent. The [native norm theorem](../../lean/p065-bipartite-profile/ProfileRealPowerNorm.lean), [actual integer cast equivalence](../../lean/p065-bipartite-profile/ProfileRealPowerInteger.lean), [independent native audit](../../lean/p065-bipartite-profile/IndependentRealPowerAudit.lean) supplement the earlier p=2 manuscripts. General triangle-free and infinity-norm scope outside this increment.

## Exact many-part saturation

For the original finite bipartite balanced-partition problem, all real finite p>=1, m>=2, k>=1 with k>=m−2, the exact attained maximum is independent of k: it is the maximum over integer 0<=b<m of min(b w,F(b)), where w=(m−1)^p and F(b)=[b(m−b)]^p. The center ceiling F(floor(m/2)) holds in this saturated range exactly when F(floor(m/2))<=ceil(m/2)w; the same inequality suffices for every positive k. For m>=4 this is equivalent to the stated logarithmic threshold on p. For integer p>=1 a certified binary midpoint search gives the exact powered value using at most logarithmically many predicate evaluations (not a bit-complexity bound); arbitrary-real comparisons remain a mathematical finite formula. For fixed real p>=2, the explicit normalized powered bound 1−1/D<=C/((m−1)w)<=1 holds for integer D>=1 and m>=64D² in the saturated range. This is not a fixed-k limit or general triangle-free theorem.

[Native saturation theorem](../../lean/p065-bipartite-profile/ProfileSaturationMain.lean), [real exponent threshold](../../lean/p065-bipartite-profile/ProfileSaturationPhase.lean), [normalized finite bound](../../lean/p065-bipartite-profile/ProfileSaturationAsymptotic.lean), [native integer midpoint search](../../lean/p065-bipartite-profile/ProfileSaturationBinary.lean), [independent audit](../../lean/p065-bipartite-profile/IndependentSaturationAudit.lean), [scope](../../lean/p065-bipartite-profile/SATURATION-SCOPE.md). Earlier manuscript versions remain immutable.

## Fixed-three high-power phase

Fixed three-part bipartite problem (k=3), real finite p>=6. Let f(x)=[x(1−x)]^p, α=3^(1/p), σ=(9−3α)/(9−α), q=floor(m/4), T=3q. For smaller shore a<=T actual minimum equals min(rounded-three B(a), single S(a)). Endpoint and central cap gates ensure the exact global maximum on two adjacent crossing shores. The explicit sufficient large-m conditions m>=8, 1<=(1/4−σ/3)m, 5p/m<=f(σ)−2f(1/4) are nonvacuous for fixed p>=6 and give exact two-neighbor reduction and absolute normalized powered error |C/(m²)^p−f(σ)|<=3p/m, with the actual epsilon theorem. The exact m=24,p=6 central-shore minimum exceeds the two-neighbor outer candidate, so the finite gate is essential; this is not an assertion of that central shore’s global maximality. The result is not an optimal threshold in p, not all finite m, not general triangle-free, and not the same error bound for the unpowered norm.

[Exact finite crossover](../../lean/p065-bipartite-profile/ProfileK3CrossSix.lean), [large-size sufficient conditions](../../lean/p065-bipartite-profile/ProfileK3LargeSix.lean), [powered error and epsilon theorem](../../lean/p065-bipartite-profile/ProfileK3AsymptoticSix.lean), [native independent audit](../../lean/p065-bipartite-profile/K3SixFreshAxiomAudit.lean), [scope](../../lean/p065-bipartite-profile/K3SIX-SCOPE.md). Earlier manuscript versions remain immutable.

## Exact cubic fixed-three central tail

For the original finite bipartite balanced three-part problem at p=3, write F_m(x)=[x(m−x)]^3 and H_m=F_m(floor(m/4))+F_m(floor((floor(m/2)+1)/2)). The global attained powered maximum equals H_m for every even m>=2 and every m>=622; the attaining example is the central complete bipartite graph with shores m+floor(m/2) and 3m−(m+floor(m/2)). For m=621, K_{384,1479} instead has exact minimum over ALL balanced partitions equal to 753769761472512, strictly above H_621=753672797134000 (difference 96964338512). Thus the least uniform central-tail threshold is exactly 622. This earlier tail theorem left smaller odd sizes unresolved. The three-part formula above covers all of them and proves that the value at 621 is the global maximum. The original norm is the cube root. The graph class remains bipartite.

[Native tail theorem](../../lean/p065-bipartite-profile/ProfileCubicTerminal.lean), [fresh actual graph theorem and adversarial witness](../../lean/p065-bipartite-profile/CubicFreshAudit.lean), [scope](../../lean/p065-bipartite-profile/CUBIC-SCOPE.md). Original manuscripts remain immutable.

## Version 0.3 (actual cloud AMS PDF)

[PDF](v0.3/paper.pdf), [LaTeX](v0.3/paper.tex), [artifact and immutable proof](v0.3/ARTIFACT.md). Bipartite graphs only: exact finite real p>=1 mathematical formulas, executable integer-power cast equivalence, original positive-extremum completeness, exact saturation in many parts, fixed-three high-p>=6 sufficient large-size gates and exact p=3 central tail622 with adverse621. This manuscript preserves its earlier 52-module native proof pin plus two fresh checked consumers. Later independent three-part proof or other subsequent results are outside this immutable manuscript version. Earlier manuscripts retained.

## General fixed k>=4 eventual bipartite optimum

For fixed integer k>=4 and finite real p>=3, all sufficiently large m, the exact original bipartite graph maximum is attained by one of the two neighboring rounded-quota crossing shores. A cut chosen as the last crossing on the proved interval gives the exact powered cost; the native original finite graph theorem supplies all balanced partitions and actual attaining complete bipartite graph. With alpha=k^(1/p) and sigma=k(k-alpha)/(k^2-alpha), the normalized powered error is at most kp/m, and the unpowered norm divided by (km)^2 converges to sigma(1-sigma)/k^2. This is not unrestricted triangle-free; the prior paper reduces that case only for sufficiently large exponents with a k-dependent threshold, not proved <=3. No arbitrary-real executable comparison or optimal finite size cutoff claim. [Native original graph proof](../../lean/p065-bipartite-profile/ProfileGeneralKTerminal.lean), [norm theorem](../../lean/p065-bipartite-profile/ProfileGeneralKNorm.lean), [scope and dependency audit](../../lean/p065-bipartite-profile/GENERALK-SCOPE.md). New source only, previous manuscript versions unchanged.

## All maximizing general-k shores

For fixed k>=4 and p>=3, all sufficiently large m and native balanced bipartite graphs, every complete-bipartite maximizing shore is exactly the last crossing j or cut=min(j+1,kq) with equal optimal powered value. The actual smaller shore b is in sigma*m-k < b <= sigma*m+1, and at least k*floor(u*m). Native necessary condition on an attaining arbitrary bipartite subgraph; complete-graph iff, not yet missing-edge sufficiency in this increment, no unrestricted triangle-free or optimal size threshold. [Original native theorem](../../lean/p065-bipartite-profile/ProfileGeneralKArgmaxNative.lean), [scope](../../lean/p065-bipartite-profile/ARGMAX-SCOPE.md). Earlier paper versions unchanged.

## All original norm extremizers

For all k>=1,m>=2,p>=1 real finite, the positive original global bipartite norm extremizers are exactly complete bipartite graphs on a maximizing shore. For m=1 the global norm is zero and proper graphs can attain. For fixed k>=4,p>=3 and all sufficiently large m, every original attaining bipartite norm extremizer is complete with smaller shore j or cut and optimal score: an exact iff, extending the previous necessary-only subgraph condition. No unrestricted triangle-free or optimal size threshold. [Original native theorem](../../lean/p065-bipartite-profile/ProfileGeneralKAllExtremizers.lean), [scope](../../lean/p065-bipartite-profile/ALLEXTREMA-SCOPE.md). Earlier paper versions unchanged.

## Exact low-real-power tripartition

For k=3, every real p in [1,2], every m>=2, h=floor(m/2), L=h(m-h), central minimum C is L^p for even m or h<=1 and otherwise min(L^p,(2h)^p+(L-2)^p). Even global maximum L^p; odd h<=10 global L^p, odd h>=69 central C attains global. Arbitrary odd m global exact max(C,H(m,p,h+1)) with H actual original-profile minimum. No simpler phase classification for h11..68, no threshold optimality or unrestricted triangle-free. Native original graph bound and attainment. [Original native theorem](../../lean/p065-bipartite-profile/ProfileLowPowerNative.lean), [scope](../../lean/p065-bipartite-profile/LOWPOWER-SCOPE.md). Earlier paper versions unchanged.

## Central even tripartition intermediate-power staircase

For k3, m=2h with h>=1, actual CENTRAL complete bipartite K_{3h,3h}, real p>=1, exact normalized central row has all minimizing smaller integer indices z classified by ordered adjacent thresholds theta_i∈(2,5/2), ties only adjacent at theta_i and unique off thresholds. For p>=5/2 balanced pair minimizes. Native original graphCost witness; h16,p9/4 unique normalized interior z=1, z0,z8 false. Not other shores, not arbitrary original partition minimizer classification, not triangle-free or an executable arbitrary-real oracle. [Original native theorem](../../lean/p065-bipartite-profile/ProfileMiddlePowerNative.lean), [scope](../../lean/p065-bipartite-profile/MIDDLEPOWER-SCOPE.md). Earlier paper versions unchanged.

## Intermediate real powers: global central extremizers

Fixed k=3, real p in [2,3], m even >=140 or m>=4000. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Exact native graph-cost and extremizer iff. Uniform sufficient thresholds, not optimal thresholds, no new odd staircase and no unrestricted triangle-free conclusion. [Native theorem](../../lean/p065-bipartite-profile/ProfileMiddleGlobalNative.lean), [scope](../../lean/p065-bipartite-profile/MIDDLEGLOBAL-SCOPE.md). Earlier paper versions unchanged.

## Intermediate real powers: tighter 74/1205 sufficient thresholds

Fixed k=3, real p in [2,3], m even >=74 or m>=1205. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Sharpened normalized rounding error 26/(3m^2) and odd penalty 2/m against the prior certified gap 1/600. Uniform sufficient thresholds, not optimal thresholds or unrestricted triangle-free conclusion. [Native theorem](../../lean/p065-bipartite-profile/ProfileMiddleGlobalTightNative.lean), [scope](../../lean/p065-bipartite-profile/MIDDLESTAGE1-SCOPE.md). Earlier paper versions unchanged.

## Intermediate real powers: tighter 60/805 sufficient thresholds

Fixed k=3, real p in [2,3], m even >=60 or m>=805. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Certified continuous gap 1/400 combines low Bernoulli and wider high-power ratio, with Stage I derivative rounding 26/(3m^2) and odd penalty 2/m. Uniform sufficient thresholds, not optimality or unrestricted triangle-free. [Native theorem](../../lean/p065-bipartite-profile/ProfileMiddleGlobalSharpNative.lean), [scope](../../lean/p065-bipartite-profile/MIDDLESTAGE2-SCOPE.md). Earlier paper versions unchanged.

## Intermediate real powers: tighter 60/693 sufficient thresholds

Fixed k=3, real p in [2,3], m even >=60 or m>=693. Actual bipartite graph norm maximum attained exactly by complete bipartite graphs of central shores a=m+floor(m/2) or 2m-floor(m/2). Certified global derivative <=55/16 reduces odd penalty to 55/(32m), retaining gap 1/400 and normalized rounding 26/(3m^2). Uniform sufficient thresholds, not optimality or unrestricted triangle-free. [Native theorem](../../lean/p065-bipartite-profile/ProfileMiddleGlobalOdd693Native.lean), [scope](../../lean/p065-bipartite-profile/MIDDLEODD693-SCOPE.md). Earlier paper versions unchanged.

## All smaller inner shores: exact exponent staircase

For fixed k=3 and complete bipartite smaller shore a=m+b, 0<b and 2b<=m, real p>=1, exact powered minimum and native attainment/universal balanced-partition lower bound iff the normalized slot z<=floor(b/2) satisfies the strictly ordered exponent staircase condition. Adjacent unique thresholds in (1,P), P=1+b(2m-b)/(2(m-b)^2)<=5/2, exact adjacent ties and unique off-threshold slot; scalar sign equivalences for p>0 but original graph uses p>=1. For odd center m=2h+1,b=h,h>=2, first threshold<2 and subsequent thresholds>2; m17,b8,p9/4 unique interior z3 and m9,b4,p2 exact min388, b0 pure cost0. This classifies normalized minimizers of the value, not by itself all quota vectors or all shores/global arbitrary-graph threshold. [Native theorem](../../lean/p065-bipartite-profile/ProfileInnerPowerNative.lean), [scope](../../lean/p065-bipartite-profile/INNERSHORE-SCOPE.md). Existing manuscript versions untouched.

## All ordinary minimizing quotas on inner shores

For real p>=1 and any positive finite k,m, ordinary (cost-only) minima satisfy low-or-whole-complement-low orientation, low residual mass <m, full quota count floor(a/m) in that orientation; no lex squares-maximal tiebreak needed. For k=3 complete bipartite smaller shore a=m+b, 0<b and 2b<=m, every actual balanced partition is a global powered-cost minimizer iff its smaller-shore counts permute (m,z,b-z) for a normalized staircase-minimizing slot z, or exactly m=2b its whole complement has that shape. The b=0 pure case also verified. m4,b2 at the exact adjacent threshold has actual ordinary ties (4,0,2), (4,1,1), (0,3,3); the middle vector fails the former squares-maximal lex predicate. m17,b8,p9/4 actual odd minimum (17,3,5); rejects (17,4,4) and (0,14,11). This is all original assignments via actual leftCount, not a count of vertex-labelled partitions, arbitrary proper-subgraph minima, or unrestricted triangle-free result. [Native theorem](../../lean/p065-bipartite-profile/ProfileInnerAllQuotas.lean), [scope](../../lean/p065-bipartite-profile/INNERQUOTA-SCOPE.md). Existing manuscript versions untouched.

## Technical preprint v0.4

[PDF](v0.4/paper.pdf), [AMS source](v0.4/paper.tex), [proof pins and render qualification](v0.4/ARTIFACT.md). Finite bipartite graphs only. Exact finite real p>=1 quota profile; executable integer-power specialization, positive norm complete extremizers, saturation, fixed k=3 p=3 exact central tail622 (adverse621), general k>=4 p>=3 eventual outer maximum and all extremizers, low-power central reductions, intermediate p in [2,3] exact global central extreme for even m>=60 or m>=693 (sufficient, not optimal size thresholds), every complete-bipartite inner shore fixed k=3 exact ordered exponent staircase and all ordinary minimizing quota assignments (whole-complement exception only at m=2b, strict tie control). No unrestricted triangle-free or executable arbitrary-real comparison claim. Earlier versions remain immutable. Actual 38-page managed-cloud seal, no external journal submission.

## All ordinary minimizing fixed-shore quotas

Original fixed-shore complete bipartite graph with arbitrary natural k, m>0, real p>=1 and actual balanced partitions: each ordinary powered-cost minimizer is characterized iff its actual left-count vector or whole complement realizes a row attaining the existing true finite minimumValue. In the low orientation, all entries may be m, or there are floor(a/m) full quotas, one distinguished low value z, and the remaining low entries differ by at most one, with exactly specified multiplicity e of d+1 and old rowOK. All tied ordinary rows allowed, no squares-maximal lexicographic restriction. Exact control k=4,m=7,a=4,p=2 has distinct (1,1,1,1),(4,0,0,0) ordinary minima at 144, first violates older lex predicate; (0,2,2,0) rejected for all real p>=1. This does not classify non-complete bipartite graph assignments, unrestricted triangle-free cases or a new asymptotic cutoff. [Native theorem](../../lean/p065-bipartite-profile/ProfileAllOrdinaryRows.lean), [scope](../../lean/p065-bipartite-profile/ALLORDINARYROWS-SCOPE.md). Existing manuscript versions untouched.

## Technical preprint v0.5

[PDF](v0.5/paper.pdf), [AMS source](v0.5/paper.tex), [proof pins and render qualification](v0.5/ARTIFACT.md). Finite bipartite graphs only. Exact finite real p>=1 quota profile; executable integer-power specialization, positive norm complete extremizers, saturation, fixed k=3 p=3 exact central tail622 (adverse621), general k>=4 p>=3 eventual outer maximum and all extremizers, low-power central reductions, intermediate p in [2,3] exact global central extreme for even m>=60 or m>=693 (sufficient, not optimal size thresholds), every complete-bipartite inner shore fixed k=3 exact ordered exponent staircase and all ordinary minimizing quota assignments (whole-complement exception only at m=2b, strict tie control). For every k>=1, m>0 and real p>=1, all ordinary minimizing quota vectors and actual balanced assignments on any fixed complete bipartite shore are exactly candidate-row realizations (up to permutation and whole complement) attaining the exact finite minimum, not merely lexicographic minima. No classification for arbitrary proper spanning subgraphs, no full triangle-free or executable arbitrary-real comparison claim. Earlier versions remain immutable. Actual 40-page managed-cloud seal, no external journal submission.

## All ordinary minimizing outer shores for general k and p

For each natural k>=4 and real p>=3 there is N>=2 such that, for every m>=N and a<=km with b=min(a,km-a)<=m, the original fixed-shore complete bipartite minimumValue equals min(generalBalancedScore(p,m,k,b), F(m,p,b)). An actual balanced partition minimizes ordinary graphCost iff the actual smaller-shore count vector (left counts or their whole complement) is rounded with balanced score <= singleton score, or singleton with singleton score <= balanced score. Both shapes qualify at equality. This includes zero/full endpoints and exact whole-shore complement symmetry. Native control k=8,m=31,a=24,p=3 has exact tie cost 4741632 and both minimizing original assignments; k=4,m=28,a=21,p=3 has singleton optimum 3176523 and excludes the primary (7,7,7,0) shape. The sufficient eventual range is not claimed optimal, and neither inner shores, arbitrary proper subgraphs, nor unrestricted triangle-free graphs are newly classified. [Native theorem](../../lean/p065-bipartite-profile/ProfileOuterSymmetric.lean), [scope](../../lean/p065-bipartite-profile/ALLOUTERORDINARY-SCOPE.md). Existing manuscript versions untouched.
