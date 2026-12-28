/- Final strengthened form of the negative answer using native Mathlib
   finite presentation and the original endomorphism image condition. -/
import IMM28Extra
import Mathlib.Algebra.Module.FinitePresentation

set_option autoImplicit false
namespace IMM28
noncomputable section
variable (k : Type) [Field k]

theorem M_not_finitely_presented : ¬ Module.FinitePresentation (R k) (M k) := by
  intro h
  letI := h
  have fg := Module.FinitePresentation.fg_ker (q k) (K k).mkQ_surjective
  rw [Submodule.ker_mkQ] at fg
  exact K_not_fg k fg

theorem M_faithful : FaithfulSMul (R k) (M k) where
  eq_of_smul_eq_smul := by
    intro r s h
    have hz : ∀ m : M k,(r-s) • m=0 := by
      intro m
      rw [sub_smul,h m,sub_self]
    exact sub_eq_zero.mp (faithful_action k (r-s) hz)

theorem original_problem_9_2_negative :
    Module.Finite (R k) (M k) ∧
    ¬ Module.FinitePresentation (R k) (M k) ∧
    FaithfulSMul (R k) (M k) ∧
    IsIMM (R k) (M k) ∧
    IsLocalization (denom k) k ∧
    IsLocalizedModule (denom k) (tailQuot k) ∧
    ¬ IsIMM k (k × k) :=
  ⟨M_finite k,M_not_finitely_presented k,M_faithful k,M_isIMM k,
    localized_ring k,tailQuot_isLocalized k,localized_notIMM k⟩

theorem boolean_ring_counterexample :
    (∀ r : R (ZMod 2), r*r=r) ∧
    Module.Finite (R (ZMod 2)) (M (ZMod 2)) ∧
    ¬ Module.FinitePresentation (R (ZMod 2)) (M (ZMod 2)) ∧
    FaithfulSMul (R (ZMod 2)) (M (ZMod 2)) ∧
    IsIMM (R (ZMod 2)) (M (ZMod 2)) ∧
    IsLocalization (denom (ZMod 2)) (ZMod 2) ∧
    IsLocalizedModule (denom (ZMod 2)) (tailQuot (ZMod 2)) ∧
    ¬ IsIMM (ZMod 2) (ZMod 2 × ZMod 2) :=
  ⟨binary_idempotence,original_problem_9_2_negative (ZMod 2)⟩

end
end IMM28
