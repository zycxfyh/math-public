# Fixed three-part bipartite high-power phase

## Scope and attribution

Li, Li, Wang and Wang, arXiv:2612.40887v1, Problem 1.5, ask about the balanced k-partition problem for triangle-free graphs and finite real p. Their Theorems 1.6 and 1.7 concern the infinity norm and, for fixed k and sufficiently large p and n, reduction to bipartite graphs. Wu, arXiv:2610.25902v1, treats k=2. This result is for finite **bipartite** graphs only, k=3, original part size m, finite real p>=6. It does not claim the general triangle-free maximum, an optimal exponent threshold, an unconditional small-m formula, the case 2<p<6, or academic priority.

Earlier verified profile modules identify the actual sum of unordered induced-edge counts to power p with the quota cost F_m,p(x)=[x(m-x)]^p on complete bipartite graphs; monotonicity handles arbitrary bipartite subgraphs, and the positive extremizer is complete. The actual original norm is C^(1/p), with C the powered maximum returned by maximumValue. The new formal asymptotic is for the powered maximum divided by (m*m)^p; no exact general-real executable comparison primitive is claimed.

## Exact new statements

Let f(x)=[x(1-x)]^p on [0,1], alpha=3^(1/p), sigma=(9-3 alpha)/(9-alpha), q=floor(m/4), T=3q. For an integer smaller shore a, put d=floor(a/3), e=a mod 3, B(a)=(3-e)F_m,p(d)+e F_m,p(d+1), S(a)=F_m,p(a). The original minimum for a<=T is exactly min(B(a),S(a)) (three_outer_exact). This includes all admissible original quota vectors, not a restriction to rounded partitions.

On [floor(m/2),T], B is nondecreasing, S nonincreasing. Let j be a last true crossing with B(j)<=S(j) and S(j+1)<=B(j+1) if j<T; a last true crossing exists. Put cut=min(j+1,T), C*=max(min(B(j),S(j)),min(B(cut),S(cut))). If T>=floor(m/2), S(T)<=B(T), and the central upper bound H=F_m,p(q)+F_m,p(floor((floor(m/2)+1)/2)) <= C*, the actual maximum is C* (three_cross_exact; existence form three_exact_if_outer_witness). There is no arbitrary-real algorithm assertion; this is a mathematical two-neighbor reduction.

The real-power crossing has 1/2<sigma<3/4, f(sigma)=3 f(sigma/3) and f(sigma)>2 f(1/4) (sigmaSix_strict_gap). In particular, the following explicit sufficient size conditions are nonvacuous for every fixed p>=6:
- m>=8;
- 1 <= (1/4-sigma/3)m;
- 5p/m <= f(sigma)-2 f(1/4).

Under these conditions, three_large_exact proves the original C=C*, and three_large_normalized proves f(sigma)-3p/m <= C/(m*m)^p <= f(sigma)+3p/m. The epsilon formulation three_high_power_asymptotic proves for every p>=6 and epsilon>0, exists N, for all integer m>=N, exists C equal to the original powered maximum with |C/(m*m)^p-f(sigma)|<epsilon. No claim of optimal sufficient size. The earlier norm bridge identifies C^(1/p) with the original balanced partition norm. A new independent central theorem center_exact_six proves the actual minimum at m=4d, shore 6d, d>=1, p>=6 is exactly 2F_m,p(d); this is not the assertion that that shore maximizes the global problem.

## Proof

1. Write D=f', DD=f''. The earlier exact derivative identity is DD=p g^(p-2)[(p-1)-(4p-2)g], g=x(1-x). On (0,1/4], DD>=0 for p>=6, hence D is increasing. The tangent at any mean mu<=1/4 supports f on [0,1/4]. At 1/2, it is bounded by the tangent at 1/4. The latter is below f(1/2) because (4/3)^p >= 1+2p/3, using log(4/3)>=1/4 and exp(t)>=1+t. If the support fails somewhere between 1/4 and 1/2, MVT gives D(u)<D(mu) and D(v)>D(mu) for mu<u<v<1/2; the previously verified first-nonincrease-propagation lemma contradicts that. Thus support is global on [0,1/2].

2. The adjacent integer-grid secant at d/m,(d+1)/m below 1/4 supports all other low grid nodes (not all intermediate reals): the secant slope is between those endpoints' derivatives, and both tangents support the low domain. For e=0 use a tangent; for e>0 use the secant. Summing over three low coordinates gives the exact rounded-three lower bound. Prior all-real profile normalization implies every original minimum is represented in one of two global orientations. For a<m, the complementary low profile has two pure bins and one residual, so has cost F_m,p(a). Both balanced and single scores are actually achievable. This yields the exact outer profile, which is later maximized via monotone crossing.

3. The central shore range m<=a<=3m/2 admits one full pure part and two rounded residuals with cost<=H. Beyond T before m, the single score is decreasing and bounded by the score at T under the endpoint gate. Complementing the bipartition handles all other shores. Thus the two-neighbor maximum is exact under the stated central gate.

4. The strict continuous gap has a thin elementary polynomial proof. Alpha lies in (1,5/4]. Set R=32 alpha(3-alpha)/(9-alpha)^2=f(sigma)^(1/p)/f(1/4)^(1/p). With t=alpha-1 in [0,1/4], 32^3 alpha(3-alpha)^3-(9-alpha)^6 = t(65536-258048t+174080t^2-33728t^3+48t^4-t^5)>=0. Indeed dropping the positive terms gives a positive lower bound for the bracket using t<=1/4. Hence R^3>=alpha^2, and (R^p)^3>=9>8, proving f(sigma)>2f(1/4).

5. MVT yields |f(x)-f(y)|<=p|x-y| on [0,1] from |f'|<=p. Choose integer d=floor(sigma m/3), a=3d<=T. Both actual outer scores after normalization are >=f(sigma)-3p/m. Each of the two central rounded coordinates is within 1/m of 1/4, so H/(m*m)^p<=2f(1/4)+2p/m. The gap condition therefore ensures the central gate. The first size condition ensures q/m>=sigma/3, giving the endpoint gate by direct comparison of g(3q/m) and alpha*g(q/m). For the upper bound, for a/m<=sigma both balanced coordinates are <=sigma/3+1/m and the total cost is <=f(sigma)+3p/m; for a/m>=sigma use the decreasing single score. The normalized error follows. Archimedean existence yields the epsilon theorem.

## Actual controls

- p=6,m=8,j=5: C=6089617.
- p=6,m=16,j=10: C=27680640625.
- p=6,m=24,j=16: the two-neighbor candidate 3057058104194 is NOT the actual maximum. The exact original central minimum at shore 36 is 3173748645888, proved by center_exact_six using the native profile, not by an external search. This verifies why the finite central gate is necessary in this theorem's use.
- The corresponding central inequality is false; m=5,p=6 fails the endpoint condition.
- Every new theorem checks in Lean4.35.0, Mathlib56a005855ea17e0b0958f73ec801ae140b0a1679, no sorry/admit/native_decide/custom axiom. Independent import audits all 67 named declarations and shows only propext, Classical.choice, Quot.sound or subsets. The earlier 35 source/object pairs are unchanged. The seven new mathematical modules plus terminal control module are eight total. The fresh audit script is not a new mathematical module and is not compiled to an object.

## Replay

Use the same pinned Lean and Mathlib with the exact earlier source hashes (three earlier profile stages and saturation). Build the eight modules in K3SIX-ORDER.txt order, then lean K3SixFreshAxiomAudit.lean in a fresh process. The source archive contains the build/verification order, prior source manifests, new source manifest and this scope; the private full archive adds actual objects, outputs, timings and retained unsuccessful diagnostics. The proof does not depend on the numerical exploratory calculations.
