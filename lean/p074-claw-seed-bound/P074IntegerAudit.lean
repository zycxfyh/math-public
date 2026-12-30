/- New independent ordinary integer P074 flow controls, UNCOMPILED.
   Exact skew and literal fixed-orientation equivalence to zero-boundary
   modular flow, never all-boundaries group connectivity. -/
import P074CounterAudit
import P074IntegerReverse
namespace P074
open Finset SimpleGraph
open scoped BigOperators

def k33Actual : SimpleGraph (Fin 6) where
  Adj x y := (x.val<3 ∧ 3≤y.val) ∨ (y.val<3 ∧ 3≤x.val)
  symm.symm := fun _ _ h=>h.elim Or.inr Or.inl
  loopless.irrefl := by
    intro x h
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega

instance : DecidableRel k33Actual.Adj := fun x y=>by
  change Decidable ((x.val<3 ∧ 3≤y.val) ∨ (y.val<3 ∧ 3≤x.val))
  infer_instance

theorem k33Actual_integer : IntNZ3Skew k33Actual := by
  have hs : ∀ v w,k33Lift v w≠0 ↔ k33Actual.Adj v w := by decide +kernel
  obtain ⟨hsk,hdiv,hfs⟩ := k33_integer_control
  exact ⟨k33Lift,hsk,hdiv,fun v w=>⟨hs v w,(hfs v w).2.2⟩⟩

theorem k33Actual_zero_modular :
    ∃ f : Assignment (Fin 6),Skew f ∧ SupportedOn k33Actual Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) :=
  integer_nz3_to_mod3 k33Actual k33Actual_integer

example : IntNZ3Skew k33Actual := (integer_nz3_iff_mod3 k33Actual).mpr k33Actual_zero_modular
example : ¬IntNZ3Skew truncGraph := trunc_no_ordinary_integer_flow

#print axioms integer_nz3_iff_mod3
#print axioms ordinary_oriented_integer_iff_mod3
#print axioms order_ge55_integer_nz3
#print axioms degree_three_triangle_no_integer_nz3
#print axioms trunc_no_oriented_integer_flow
#print axioms k33Actual_integer
#print axioms k33Actual_zero_modular
end P074
