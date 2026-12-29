# P065 p=3 fixed k=3 central phase — fully qualified native Lean result

Nine new proof modules and an independent fresh consumer all passed Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The candidate evidence below is auxiliary; the actual conclusion follows from the compiled original graph proof, not from hosted enumeration.

## Verified theorem
Let m=n/3, p=3, original bipartite powered maximum C_m. H_m=F_{m,3}(floor(m/4))+F_{m,3}(floor((floor(m/2)+1)/2)), where F_{m,3}(x)=[x(m−x)]^3.
1. For m>=2 and 0<=b<=floor(m/2), exact original graph minimum at shore a=m+b is F_{m,3}(floor(b/2))+F_{m,3}(ceil(b/2)). In particular H_m is the exact central shore (a=m+floor(m/2)) and maximum among central shores.
2. H_m is the global original bipartite powered maximum for every even m>=2 and every m>=622 (both parities).
3. m=621 is a genuine noncentral counterexample: at a=384 the actual original minimum is 753769761472512, H_621=753672797134000, difference 96964338512. Hence the **least uniform central-tail threshold** is exactly 622: (forall m>=N, maximumValue 3 3 m=some H_m) iff 622<=N. It does not classify all smaller odd m; the 192 odd cases where outer upper bound exceeds H are not necessarily actual counterexamples.
4. Original norm is C_m^(1/3) from earlier exact native norm bridge. Only bipartite graphs. Do not claim unrestricted triangle-free, all p, or novel priority.

Original specific source Li, Li, Wang, Wang [arXiv:2612.40887v1](https://arxiv.org/html/2612.40887v1) Problem1.5, lines73-80; Thm1.7 lines112-120 only general high-p reduction (p_0(k) unknown); original question Balogh/Clemen/Lidicky 2024 [10 problems for partitions of triangle-free graphs](https://www.sciencedirect.com/science/article/pii/S0195669823001592) Q1.7. Wu [arXiv:2610.25902v1](https://arxiv.org/html/2610.25902v1) k=2 only. Targeted search same day found no explicit cubic fixed-three uniform threshold prior; not sufficient to claim priority.

## Math proof
Normalize f(x)=[x(1-x)]^3. For x+y=s<=1/2, t=xy, A=s(1-s):
f(x)+f(y)=A^3+3s(1-s)^2(2s−1)t+3(1−s)(3s−2)t²+2t³.
On 0<=t<=s²/4<=1/16 the polynomial is nonincreasing: L<=0, Q<=−3/4, factor difference by t'−t, positive cubic contribution <=(t'+2t)/8, negative quadratic dominates. Integer product is maximal at floor/ceil pair. If complementary residual b'=m−b>=b, trim two low coordinates to b (preserves low and monotonicity), giving same lower bound. Previous exact orientation normalization ensures all original minimizers represented; m+b<m+floor(m/2)+1 has one pure bin in each low orientation for b>0, row t=1,e=0. b=0 pure zero case. Both normalized pair and witness exact; hence central maximum H.

Outside central range on smaller shore a<m, two achievable costs are rounded-three B(a) and single S(a); their min is an UPPER bound only. F''=6g−30g²<=3/10 since 3/10−F''=30(g−1/10)². MVT proves tangent upper f(x)<=f(u)+D(u)(x−u)+(3/20)(x−u)² (modified f−3x²/20 concave). Rounded-three weighted deviations sum zero and weighted squares e(3−e)/(3m²)<=2/(3m²), so B(a)/m^6<=3f(a/(3m))+1/(10m²). For a/m<=r and r<=1, low monotonicity gives bound at r/3; for a/m>=r>=1/2 use decreasing single cost <=f(r).

For even m, sum of central normalized coordinates =1/2, cubic pair monotonic product implies H/m^6>=2f(1/4)=27/2048, regardless of divisibility by4. r=309/500 and m>=44 exact rational:
3f(r/3)+1/(10*44²)=24916972873673473/1890625000000000000 < 27/2048;
f(r)=205577480903859/15625000000000000 < 27/2048.
Even m2..42: 21 explicit last-crossing witnesses and both scores below H, checked at two adjacent shores using global monotonicity of B and high S. No exhaustive graph enumeration.

For general m>=16, center q=floor(m/4), z=floor((floor m/2+1)/2) both within1/m of quarter. Exact identity for |u|<=1/16:
f(1/4+u)−f(1/4)−27u/512=u²(9/256−7u/16−3u²/16+3u³/2−u⁴)>=0. Bound bracket by u<=1/16, u²<=1/256, u³>=−1/4096, u⁴<=1/65536. Thus H/m^6>=2f(1/4)−27/(1024m) from q+z=floor(m/2). r=30917/50000, m>=667 exact rational, both upper bounds strictly below lower H:
H_lower at m=667 =17955/1366016;
3f(r/3)+1/(10*667²)=22202426139474739730654787709710959/1689187921875000000000000000000000000;
f(r)=205367628827168177057774631/15625000000000000000000000000.
All inequalities verified hosted exact rational. Odd m623..665 have 22 explicit crossing witnesses, verified similarly. Combined even and analytic all m>=667 gives every m>=622.

At m621,a384 original full feasible ordered triple count choose(386,2)=74305, since a<m. Hosted exact direct independent enumeration min=753769761472512, only permutations of (384,0,0), H=753672797134000. Separate previously verified one-exception profile check considered every 311 legal low primary row z≤310, plus complementary single; min same. Native certificate uses existing rowOf and rowCostNat, 20 shards of 16 indices (including padded invalid indices returning true), ordinary decide, rowOf_complete ties actual rows and rowCostNat_cast transfers scores exactly. All actual legal rows lower, complement_three_low from existing high-p module (only needs p>=1), exact candidate_single upper. No external oracle/native_decide or full outer max exhaustive kernel computation. Genuine lower bound at 621 establishes minimal uniform tail via m621.

## Actual hosted controls (new scope, no repeated Lean)
- Range m=2..1024, all a=0..m, 525822 scalar upper bound entries. Even 512 part sizes had no upper score above H. Odd 192 upper scores above H; last m621,a384. Do not treat upper-only exceedances as exact.
- Even m 2..42 crossing j: [1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,19,21,22,23,24,25].
- Odd m623,625,..665 crossing j: [385,386,387,388,390,391,392,393,395,396,397,398,400,401,402,403,405,406,407,408,409,411]. Smallest strict gap among these at m655=54045487360. Each checked both adjacent outer amounts <= center. Cert code norm_num on concrete integer data.
- Exact independent adverse m621,a384: direct 74305 full tuples and alternative 311 normalized rows; both as above. No model or machine invoked.

## Native verification
The nine proof modules in CUBIC-ORDER.txt were actually compiled in order using exact previously verified 43-module objects; CUBIC-DEPENDENCIES-SHA256SUMS binds that predecessor. The final fresh consumer CubicFreshAudit.lean was checked independently in a separate Lean process, without an output object. It includes the direct original SimpleGraph upper/central attainment (cubic_original_graph_exact) and compulsory strict adverse lower on K_{384,1479} (cubic_original_621_adverse), 2 positive and 3 adversarial controls, and 75 named axiom reports. They use only the standard logical axioms or subsets, no sorry/admit, no native_decide/external axioms. The actual profile theorem cubic_central_tail_iff is an iff on the least universal tail for integer m. Original norm uses the previously verified original_norm_maximum. Acknowledgment: initial formulation and prior original paper cited above; priority not claimed. Neither the unrestricted triangle-free case nor all smaller odd m nor an assertion at other p is proved.
