/- Independent import checks of the original problem's actual statement. -/
import IMM28Final
set_option autoImplicit false

#check IMM28.IsIMM
#check IMM28.counterexample
#check IMM28.original_problem_9_2_negative
#check IMM28.boolean_ring_counterexample
#print axioms IMM28.localized_ring
#print axioms IMM28.end_lifts
#print axioms IMM28.coordinate_equations
#print axioms IMM28.tail_diagonal_scalar
#print axioms IMM28.all_endomorphisms_scalar
#print axioms IMM28.M_finite
#print axioms IMM28.M_isIMM
#print axioms IMM28.tailQuot_isLocalized
#print axioms IMM28.localized_notIMM
#print axioms IMM28.counterexample
#print axioms IMM28.binary_counterexample
#print axioms IMM28.K_not_fg
#print axioms IMM28.M_not_finitely_presented
#print axioms IMM28.M_faithful
#print axioms IMM28.binary_idempotence
#print axioms IMM28.original_problem_9_2_negative
#print axioms IMM28.boolean_ring_counterexample

namespace IMM28IndependentAudit
open IMM28
theorem actual_source_imm : IsIMM (R (ZMod 2)) (M (ZMod 2)) :=
  M_isIMM (ZMod 2)
theorem actual_localized_nonimm : ¬ IsIMM (ZMod 2) (ZMod 2 × ZMod 2) :=
  localized_notIMM (ZMod 2)
theorem projection_not_scalar :
    ¬ ∃ r : ZMod 2, ∀ m : ZMod 2 × ZMod 2, projection (ZMod 2) m = r • m := by
  rintro ⟨r,hr⟩
  have h1 := congrArg Prod.fst (hr (1,0))
  have h2 := congrArg Prod.snd (hr (0,1))
  change 1=r*1 at h1
  change 0=r*1 at h2
  exact one_ne_zero (h1.trans h2.symm)
theorem distinct_third_line_control :
    inLine (ZMod 2) 0 1 0 ∧ inLine (ZMod 2) 1 0 1 ∧
    inLine (ZMod 2) 2 1 1 ∧ ¬ inLine (ZMod 2) 2 1 0 := by
  unfold inLine
  decide
#print axioms actual_source_imm
#print axioms actual_localized_nonimm
#print axioms projection_not_scalar
#print axioms distinct_third_line_control
end IMM28IndependentAudit
