import MatchOrdinaryLower
import MatchOrdinaryUpper
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

theorem ordinary_rank2_exact {m d : Nat} (hm : 2≤m) (hd : LeastExponent m d) :
    PathExact (target (by omega : 0<m)) none (2*m+d-1) := by
  have hL:=double_exponent hm hd
  refine ⟨?_,?_⟩
  · obtain ⟨t,hheight,hc⟩:=ordinary_upper hm hL.1
    refine ⟨t,hc,?_⟩
    intro p hp
    have h:=actualCost_le_height p t
    omega
  · intro t hcost hc
    obtain ⟨p,hp,h⟩:=ordinary_exact_lower hm hL t hc
    have ht:=hcost p hp
    omega

theorem worst_rank2_announcement_exact {m d : Nat} (hm : 2≤m) (hd : LeastExponent m d) :
    PathExact (target (by omega : 0<m)) (some 0) (2*m+d-2) ∧
    PathExact (target (by omega : 0<m)) (some 1) m ∧
    PathExact (target (by omega : 0<m)) none (2*m+d-1) ∧
    max (2*m+d-2) m+1=2*m+d-1 := by
  refine ⟨exact_rank2_ann0_paths hm hd,arbitrary_rank2_ann1_actual (by omega : 0<m),ordinary_rank2_exact hm hd,?_⟩
  omega
#print axioms ordinary_rank2_exact
#print axioms worst_rank2_announcement_exact
#check worst_rank2_announcement_exact
end MatchingCount.RankTwo.AnnZero.ExactCandidate
