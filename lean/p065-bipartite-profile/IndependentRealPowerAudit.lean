import ProfileRealPowerNorm

open SimpleGraph
open SparsePartition.RealPower

/- A fresh consumer of the full seven-module delta; no external oracle. -/
#check original_norm_maximum
#check original_bipartite_maximum
#check native_minimum
#check extremizer_complete
#check norm_extremizer_complete
#check minimumNat_cast
#check maximumNat_cast
#check linear_candidate_bound

#print axioms g_deriv
#print axioms first_deriv
#print axioms second_deriv
#print axioms first_nonincrease_propagates
#print axioms delta_nonincrease_propagates
#print axioms forbid_three_low
#print axioms exists_minimal
#print axioms pair_minimal
#print axioms complement_minimal
#print axioms low_orientation
#print axioms residual_mass_lt
#print axioms low_tail_after_max
#print axioms one_exception_low
#print axioms low_candidate_of_minimal
#print axioms candidate_realized
#print axioms exact_minimum
#print axioms rowOf_sound
#print axioms rowOf_complete
#print axioms values_iff
#print axioms linear_candidate_bound
#print axioms native_minimum
#print axioms original_bipartite_maximum
#print axioms minimumNat_cast
#print axioms maximumNat_cast
#print axioms strict_missing_cost
#print axioms extremizer_complete
#print axioms original_norm_maximum
#print axioms norm_extremizer_complete

-- Executable exact integer profile and original native graph semantics.
theorem independent_integer_native :
    (∃ q : Fin 4 ⊕ Fin 14→Fin 2, SparsePartition.balanced 9 q ∧
      graphCost 3 (completeBipartiteGraph (Fin 4) (Fin 14)) q=(5488:ℝ)) ∧
    ∀ q : Fin 4 ⊕ Fin 14→Fin 2, SparsePartition.balanced 9 q →
      (5488:ℝ)≤graphCost 3 (completeBipartiteGraph (Fin 4) (Fin 14)) q := by
  obtain ⟨c,hc,hq,hall⟩ := native_minimum (k:=2) (m:=9) (a:=4) (p:=3)
    (by decide) (by norm_num) (by decide)
  have h : minimumNat 3 2 9 4=some 5488 := by decide
  have he := minimumNat_cast 3 2 9 4 (by decide)
  rw [h] at he
  change minimumValue (3:ℝ) 2 9 4=some (5488:ℝ) at he
  have hcc := Option.some.inj (hc.symm.trans he)
  subst c
  exact ⟨hq,hall⟩

-- Genuine non-integer exponent in the original graph model.
theorem independent_fractional_native :
    ∃ c, minimumValue (3/2:ℝ) 3 3 2=some c ∧
      (∃ q : Fin 2 ⊕ Fin 7→Fin 3, SparsePartition.balanced 3 q ∧
        graphCost (3/2:ℝ) (completeBipartiteGraph (Fin 2) (Fin 7)) q=c) ∧
      ∀ q : Fin 2 ⊕ Fin 7→Fin 3, SparsePartition.balanced 3 q →
        c≤graphCost (3/2:ℝ) (completeBipartiteGraph (Fin 2) (Fin 7)) q := by
  exact native_minimum (by decide) (by norm_num) (by decide)

theorem independent_integer_gap :
    minimumNat 1 3 4 6=some 4 ∧ minimumNat 3 2 9 4=some 5488 ∧
      minimumNat 3 2 9 19=none ∧ minimumNat 3 2 9 18=some 0 ∧
      minimumNat 7 1 9 18=none ∧ minimumNat 3 2 9 4≠some 6344 := by decide

#print axioms independent_integer_native
#print axioms independent_fractional_native
#print axioms independent_integer_gap
