import MatchPairPrefixPath
namespace MatchingCount.PairPrefix
open DenseLeaf WeightedLower FullPair DenseMode

theorem restricted_median_bound {m d C : Nat} (hm:3≤m) (hd:m≤2^d)
    (t u:Tree m) (cs:State m) (h:PairRun [] t cs u m)
    (hc:Correct (medianKey hm) (some ((m+1)/4)) [] t)
    (hp:CompletePairs cs) (p:Order m) (hi:Function.Injective p)
    (hs:Respects p cs)
    (hb:∀ q,Legal (medianKey hm) (some ((m+1)/4)) q→actualCost q t≤C) :
    3*m-1+(m+1)/4≤C+d := by
  let r:=(m+1)/4
  let s:=m-2*r
  have hsum:2*r+s=m:=by dsimp [r,s];omega
  have hk:2*r+s=(medianKey hm).val+1:=by simp [medianKey];omega
  have hj:(medianKey hm).val+1≤m:=by simp [medianKey];omega
  have H:=restricted_full_pair_bound (medianKey hm) hk hj t u cs h hc hp p hi hs C hb
  have hM:M r s=m.choose r*(m-r).choose s*2^s:=by
    unfold M
    rw [hsum,show r+s=m-r by omega]
  change (m.choose r*(m-r).choose s)*2^(m+(m-1)-r)≤2^C at H
  have H':M r s*2^(m-1+r)≤2^C:=by
    rw [hM,mul_assoc,←pow_add]
    convert H using 1
    congr 2
    omega
  have HD:2^(2*m-1)<m*M r s:=M_dense m hm
  have H1:2^(3*m-2+r)<(m*M r s)*2^(m-1+r):=by
    rw [show 3*m-2+r=(2*m-1)+(m-1+r) by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right HD (by positivity)
  have H2:(m*M r s)*2^(m-1+r)≤2^(C+d):=by
    rw [pow_add 2 C d]
    calc
      _=(M r s*2^(m-1+r))*m := by ring
      _≤2^C*2^d:=Nat.mul_le_mul H' hd
  by_contra hn
  have h3:C+d≤3*m-2+r:=by dsimp [r] at *;omega
  exact (not_lt_of_ge (H2.trans (Nat.pow_le_pow_right (by omega) h3))) H1

#print axioms restricted_median_bound
end MatchingCount.PairPrefix
