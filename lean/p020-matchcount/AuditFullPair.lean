import MatchFullLower
import MatchFullAnnotate
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero

def RepPathExact {m r : Nat} (hr : 0<r) (hm : r≤m) (C : Nat) : Prop :=
  (∃ t : SmallTree m, RepCorrect hr hm t ∧ ∀ q : Fin m→Fin m, Function.Injective q → repCost q t≤C) ∧
    ∀ t : SmallTree m, (∀ q : Fin m→Fin m, Function.Injective q → repCost q t<C) → ¬RepCorrect hr hm t

theorem full_pair_sandwich {m r C : Nat} (hr : 0<r) (hm : 2*r≤m)
    (hOpt : RepPathExact hr (by omega : r≤m) C) :
    (∃ T : Tree m, Correct (fullTarget hr (by omega : r≤m)) (some r) [] T ∧
      ∀ p, Legal (fullTarget hr (by omega : r≤m)) (some r) p → actualCost p T≤C+r) ∧
    ∀ T : Tree m, (∀ p, Legal (fullTarget hr (by omega : r≤m)) (some r) p → actualCost p T<C+1) →
      ¬Correct (fullTarget hr (by omega : r≤m)) (some r) [] T := by
  obtain ⟨⟨t,hc,hcost⟩,hl⟩:=hOpt
  refine ⟨full_pair_selector_upper hr (by omega) t hc C hcost,?_⟩
  intro T ht hc
  have hh:=full_pair_lower_reduction hr (by omega : r≤m) T hc
  apply hl (compress T) _ hh.1
  intro q hq
  have hbound:=hh.2 q hq
  have horig:=ht (blockOrder q (fun _=>false)) (block_legal hr (by omega) q hq _)
  omega

#print axioms full_pair_sandwich
#check full_pair_sandwich
end MatchingCount.FullPair
