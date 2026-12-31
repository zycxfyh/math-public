/- STATIC CANDIDATE. Thin cyclic index arithmetic; no claim of a full
   graph bridge until the finite shortest-walk construction is accepted. -/
import FCSullivanMixed
import Mathlib.Tactic.SplitIfs
namespace FCSullivanLocal

def cyclicNext {L : Nat} (i : Fin L) : Fin L :=
  ⟨if i.val + 1 < L then i.val + 1 else 0, by
    have hi := i.isLt
    split_ifs <;> omega⟩
def cyclicPrev {L : Nat} (i : Fin L) : Fin L :=
  ⟨if i.val = 0 then L - 1 else i.val - 1, by
    have hi := i.isLt
    split_ifs <;> omega⟩
theorem prev_next {L : Nat} (i : Fin L) : cyclicPrev (cyclicNext i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases hs : i.val + 1 < L
  · simp [cyclicNext, cyclicPrev, hs]
  · have he : L - 1 = i.val := by omega
    simpa [cyclicNext, cyclicPrev, hs] using he
theorem next_prev {L : Nat} (i : Fin L) : cyclicNext (cyclicPrev i) = i := by
  apply Fin.ext
  have hi := i.isLt
  simp only [cyclicNext, cyclicPrev]
  split_ifs <;> omega
def cyclePerm (L : Nat) : Fin L ≃ Fin L where
  toFun := cyclicNext
  invFun := cyclicPrev
  left_inv := prev_next
  right_inv := next_prev

theorem cycle_no_period_two {L : Nat} (hL : 3 ≤ L) (i : Fin L) :
    cyclePerm L (cyclePerm L i) ≠ i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  change (cyclicNext (cyclicNext i)).val = i.val at he
  simp only [cyclicNext] at he
  split_ifs at he <;> omega

/-- Distance along a positively oriented cycle, zero only at the same index. -/
def forwardDistance {L : Nat} (i j : Fin L) : Nat :=
  if i.val ≤ j.val then j.val - i.val else L + j.val - i.val

theorem long_distance_two_successors {L : Nat} (hL : 3 ≤ L) (i j : Fin L)
    (h : L - 2 ≤ forwardDistance i j) :
    i = cyclePerm L j ∨ i = cyclePerm L (cyclePerm L j) := by
  have hi := i.isLt
  have hj := j.isLt
  suffices he : i.val = (cyclicNext j).val ∨
    i.val = (cyclicNext (cyclicNext j)).val by
    rcases he with he | he
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (Fin.ext he)
  simp only [forwardDistance] at h
  simp only [cyclicNext]
  split_ifs at h ⊢ <;> omega

theorem cycle_mixed_card {L : Nat} (hL : 3 ≤ L) (O I : Finset (Fin L))
    (hO : O.Nonempty) (hI : I.Nonempty)
    (h : ∀ i ∈ I, ∀ o ∈ O, L - 2 ≤ forwardDistance o i) :
    O.card + I.card ≤ 3 :=
  mixed_card_le_three (cyclePerm L) (cycle_no_period_two hL) O I hO hI
    (fun i hi o ho => long_distance_two_successors hL o i (h i hi o ho))

end FCSullivanLocal
