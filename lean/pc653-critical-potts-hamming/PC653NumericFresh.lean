import PC653LocalExact
open PC653Numeric

theorem fresh_tv : tv sampleCnt = (63:Rat)/160 :=
  (tv_eq_iff 1 2 0 0 (by decide)).2 (Or.inl (by decide))
theorem fresh_tv_false : ¬tv sampleCnt ≤ (1:Rat)/4 := by decide +kernel
theorem fresh_old_blue : p sampleCnt 0 1 = (9:Rat)/20 := by decide +kernel
theorem fresh_new_blue : p sampleCnt 1 1 = (27:Rat)/32 := by decide +kernel
theorem fresh_unequal : p sampleCnt 0 1 ≠ p sampleCnt 1 1 := by decide +kernel
#print axioms fresh_tv
#print axioms fresh_tv_false
#print axioms fresh_old_blue
#print axioms fresh_new_blue
#print axioms fresh_unequal
#print axioms PC653Numeric.coupling_nonneg
#print axioms PC653Numeric.tv_upper
#print axioms PC653Numeric.tv_eq_iff
#print axioms PC653Numeric.coupling_old_marginal
#print axioms PC653Numeric.coupling_new_marginal
#print axioms PC653Numeric.coupling_total
#print axioms PC653Numeric.coupling_mismatch
#print axioms PC653Numeric.local_gap_control
