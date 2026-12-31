import FCSTParityCount
import FCSTParityRotateAudit

open FCSTParity

namespace FCSTParityCountAudit

theorem concrete_pair : ({0, 1} : Finset Nat).card % 2 = 0 := by decide

theorem concrete_second :
    ∃ other ∈ ({0, 1, 2, 3} : Finset Nat).filter (fun x => x < 2),
      other ≠ 0 := by
  exact exists_other_closing {0, 1, 2, 3} (fun x : Nat => x < 2)
    (by decide) (fun x => if x = 2 then 3 else 2)
    (by
      intro x hx
      have h : x = 2 ∨ x = 3 := by
        simp at hx
        omega
      rcases h with rfl | rfl <;> decide)
    (by
      intro x hx
      have h : x = 2 ∨ x = 3 := by
        simp at hx
        omega
      rcases h with rfl | rfl <;> decide)
    (by
      intro x hx
      have h : x = 2 ∨ x = 3 := by
        simp at hx
        omega
      rcases h with rfl | rfl <;> decide)
    0 (by decide)

#print axioms FCSTParity.paired_card_even
#print axioms FCSTParity.even_options
#print axioms FCSTParity.exists_other_closing
#print axioms concrete_second

end FCSTParityCountAudit
