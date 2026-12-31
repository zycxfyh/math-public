import OPL168ActiveMax
import Mathlib.Tactic.NormNum
open OPL168

-- Finite interval slack at y=1: rows are y>=0 and y<=3.
-- Direction +1 hits upper constraint at t=2, and not before.
def exSlack : Bool → ℚ := fun b => if b then 2 else 1
def exDrift : Bool → ℚ := fun b => if b then -1 else 1
example : ∃ t : ℚ, 0 < t ∧
    (∀ j ∈ (Finset.univ : Finset Bool), 0 ≤ exSlack j + t * exDrift j) ∧
    (∀ j ∈ (Finset.univ : Finset Bool), exSlack j = 0 → exSlack j + t * exDrift j = 0) ∧
    (∃ j ∈ (Finset.univ : Finset Bool), 0 < exSlack j ∧ exDrift j < 0 ∧
      exSlack j + t * exDrift j = 0) :=
  first_boundary Finset.univ exSlack exDrift
    (by intro j hj; cases j <;> norm_num [exSlack])
    (by intro j hj h; cases j <;> norm_num [exSlack] at h)
    ⟨true,Finset.mem_univ _,by norm_num [exDrift]⟩
-- Without a decreasing direction no finite positive boundary hit is forced.
example : ¬ ∃ t : ℚ, 0 < t ∧ 1+t=0 := by
  rintro ⟨t,ht,he⟩
  linarith
#print axioms first_boundary
#print axioms boundary_linear
#print axioms boundary_nonzero
#print axioms exists_active_separating
