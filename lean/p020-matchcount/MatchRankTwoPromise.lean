import MatchDecisionPath
namespace MatchingCount
namespace RankTwo

def target {m : Nat} (hm : 0 < m) : Key m := ⟨1,by omega⟩
def zeroPair {m : Nat} (hm : 0 < m) : Fin m := ⟨0,hm⟩

theorem pairOf_left {m : Nat} (j : Fin m) : pairOf (left j) = j := by
  apply Fin.ext
  change (2*j.val)/2 = j.val
  omega

theorem pairOf_right {m : Nat} (j : Fin m) : pairOf (right j) = j := by
  apply Fin.ext
  change (2*j.val+1)/2 = j.val
  omega

theorem two_positions_distinct {m : Nat} (p : Order m) (hi : Function.Injective p) (j : Fin m) :
    (p (left j)).val ≠ (p (right j)).val := by
  intro h
  exact pair_distinct j (hi (Fin.ext h))

theorem small_key_in_pair {m : Nat} (hm : 0 < m) (p : Order m) (hi : Function.Injective p)
    (j : Fin m) (hl : p (left j) ≤ target hm) (hr : p (right j) ≤ target hm)
    (x : Key m) (hx : p x ≤ target hm) : x = left j ∨ x = right j := by
  by_cases h1 : x = left j
  · exact Or.inl h1
  by_cases h2 : x = right j
  · exact Or.inr h2
  have hxl : (p x).val ≠ (p (left j)).val := fun h => h1 (hi (Fin.ext h))
  have hxr : (p x).val ≠ (p (right j)).val := fun h => h2 (hi (Fin.ext h))
  have hlr := two_positions_distinct p hi j
  change (p x).val ≤ 1 at hx
  change (p (left j)).val ≤ 1 at hl
  change (p (right j)).val ≤ 1 at hr
  omega

theorem pairCount_one_of_pair {m : Nat} (hm : 0 < m) (p : Order m) (hi : Function.Injective p)
    (j : Fin m) (hl : p (left j) ≤ target hm) (hr : p (right j) ≤ target hm) :
    pairCount p (target hm) = 1 := by
  have hs : (Finset.univ.filter fun i : Fin m => p (left i) ≤ target hm ∧ p (right i) ≤ target hm) = {j} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro h
      rcases small_key_in_pair hm p hi j hl hr (left i) h.1 with he|he
      · simpa only [pairOf_left] using congrArg pairOf he
      · simpa only [pairOf_left,pairOf_right] using congrArg pairOf he
    · intro h
      subst i
      exact ⟨hl,hr⟩
  simp [pairCount,hs]

theorem exists_top_pair {m : Nat} (hm : 0 < m) (p : Order m)
    (hp : Legal (target hm) (some 1) p) :
    ∃ j : Fin m, p (left j) ≤ target hm ∧ p (right j) ≤ target hm := by
  have hc : (Finset.univ.filter fun j : Fin m => p (left j) ≤ target hm ∧ p (right j) ≤ target hm).card = 1 := hp.2
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin m => p (left j) ≤ target hm ∧ p (right j) ≤ target hm).card)
  exact ⟨j,(Finset.mem_filter.mp hj).2⟩
end RankTwo
end MatchingCount
