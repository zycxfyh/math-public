import P022MinimaxSentence

namespace P022
open scoped FirstOrder Filter IsMulCommutative

/-- Actual rational center contains a copy of Q. This controls the distinction
between a finite scalar system and the infinite-order field case. -/
theorem rational_center_infinite : Infinite (Subgroup.center (Heisenberg ℚ)) :=
  Infinite.of_injective
    (fun q : ℚ => (⟨Heisenberg.central q,Heisenberg.central_mem_center q⟩ :
      Subgroup.center (Heisenberg ℚ)))
    (fun _ _ h => Heisenberg.central_injective (congrArg Subtype.val h))

theorem rational_center_no_minimax_presentation :
    ¬ Nonempty (MinimaxAbelianPresentation (Subgroup.center (Heisenberg ℚ))) := by
  rintro ⟨D⟩
  letI : Infinite (Subgroup.center (Heisenberg ℚ)) := rational_center_infinite
  letI : Finite (Subgroup.center (Heisenberg ℚ)) :=
    finite_center_of_scalar_minimax D Heisenberg.e1 Heisenberg.e2
      (Heisenberg.central 1) Heisenberg.standard_scalar_axioms
  exact not_finite (Subgroup.center (Heisenberg ℚ))

/-- A nontrivial finite scalar unit need not have infinite order. -/
theorem cyclic3_nontrivial_unit_order :
    (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 ∧
    (Multiplicative.ofAdd (1 : ZMod 3))^3=1 := by
  decide +kernel

end P022
