import MatchRankTwoPromise
namespace MatchingCount
namespace RankTwo

def moveVal (j x : Nat) : Nat :=
  if x < 2*j then x+2 else if x < 2*j+2 then x-2*j else x

def moveFront {m : Nat} (j : Fin m) (x : Key m) : Key m :=
  ⟨moveVal j.val x.val,by
    have hx := x.isLt
    have hj := j.isLt
    unfold moveVal
    split_ifs <;> omega⟩

theorem move_injective {m : Nat} (j : Fin m) : Function.Injective (moveFront j) := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change moveVal j.val a.val = moveVal j.val b.val at he
  unfold moveVal at he
  split_ifs at he <;> omega

theorem move_legal {m : Nat} (hm : 0 < m) (j : Fin m) : Legal (target hm) (some 1) (moveFront j) := by
  refine ⟨move_injective j,pairCount_one_of_pair hm _ (move_injective j) j ?_ ?_⟩
  · change moveVal j.val (2*j.val) ≤ 1
    unfold moveVal
    split_ifs <;> omega
  · change moveVal j.val (2*j.val+1) ≤ 1
    unfold moveVal
    split_ifs <;> omega

theorem move_changes_answer {m : Nat} (hm : 0 < m) (j : Fin m) (hj : j ≠ zeroPair hm) :
    moveFront j (target hm) ≠ target hm := by
  intro h
  have hval := congrArg Fin.val h
  change moveVal j.val 1 = 1 at hval
  have hn : j.val ≠ 0 := fun he => hj (Fin.ext he)
  unfold moveVal at hval
  split_ifs at hval <;> omega

theorem move_flip {m : Nat} (j : Fin m) (a b : Key m) (hab : a < b)
    (h : ¬ moveFront j a < moveFront j b) : pairOf b = j ∧ pairOf a ≠ pairOf b := by
  change a.val < b.val at hab
  change ¬ moveVal j.val a.val < moveVal j.val b.val at h
  have hf : b.val / 2 = j.val ∧ a.val / 2 ≠ b.val / 2 := by
    unfold moveVal at h
    split_ifs at h <;> omega
  refine ⟨Fin.ext hf.1,?_⟩
  intro he
  exact hf.2 (congrArg Fin.val he)

def swapVal (x : Nat) : Nat := if x=0 then 1 else if x=1 then 0 else x

def swapFirst {m : Nat} (hm : 0 < m) (x : Key m) : Key m :=
  ⟨swapVal x.val,by have hx := x.isLt; unfold swapVal; split_ifs <;> omega⟩

theorem swap_injective {m : Nat} (hm : 0 < m) : Function.Injective (swapFirst hm) := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change swapVal a.val = swapVal b.val at he
  unfold swapVal at he
  split_ifs at he <;> omega

theorem swap_legal {m : Nat} (hm : 0 < m) : Legal (target hm) (some 1) (swapFirst hm) := by
  refine ⟨swap_injective hm,pairCount_one_of_pair hm _ (swap_injective hm) (zeroPair hm) ?_ ?_⟩
  · change swapVal 0 ≤ 1
    decide
  · change swapVal 1 ≤ 1
    decide

theorem swap_changes_answer {m : Nat} (hm : 0 < m) : swapFirst hm (target hm) ≠ target hm := by
  intro h
  have hv := congrArg Fin.val h
  change swapVal 1 = 1 at hv
  simp [swapVal] at hv

theorem swap_flip {m : Nat} (hm : 0 < m) (a b : Key m) (hab : a < b)
    (h : ¬ swapFirst hm a < swapFirst hm b) : pairOf a = pairOf b := by
  change a.val < b.val at hab
  change ¬ swapVal a.val < swapVal b.val at h
  apply Fin.ext
  change a.val/2 = b.val/2
  unfold swapVal at h
  split_ifs at h <;> omega

theorem baseline_legal {m : Nat} (hm : 0 < m) : Legal (target hm) (some 1) (id : Order m) := by
  refine ⟨Function.injective_id,pairCount_one_of_pair hm _ Function.injective_id (zeroPair hm) ?_ ?_⟩
  · change 0 ≤ 1; decide
  · change 1 ≤ 1; decide
end RankTwo
end MatchingCount
