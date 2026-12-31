import PC691KiteRepeat
open PC691
noncomputable section
namespace PC691IndependentAudit

theorem third_pair {A : ℝ} (hA : 0 < A) (hA1 : A < 1) :
    kitePair A 7 (-2) := by
  have h := (kite_repetition_exact hA hA1 3 2).mpr (by decide)
  norm_num at h
  exact h

theorem fourth_pair_fails {A : ℝ} (hA : 0 < A) (hA1 : A < 1) :
    ¬ kitePair A 7 (-6) := by
  have h : ¬ kitePair A (2*(3:ℝ)+1) (2*(3:ℝ)-4*(3:ℝ)) :=
    fun hp => (Nat.lt_irrefl 3) ((kite_repetition_exact hA hA1 3 3).mp hp)
  norm_num at h
  exact h

#print axioms PC691.supports_unique
#print axioms PC691.support_margin_nonneg
#print axioms PC691.node_step
#print axioms PC691.node_wrap
#print axioms PC691.even_margin
#print axioms PC691.odd_margin
#print axioms PC691.affine_pos_between
#print axioms PC691.endpoint_blocks_iff
#print axioms PC691.nat_endpoint_blocks_iff
#print axioms PC691.trace_drift_zero
#print axioms PC691.mass_drift
#print axioms PC691.mass_nonneg
#print axioms PC691.repetition_bound
#print axioms PC691.kitePair_iff
#print axioms PC691.kite_pair_step
#print axioms PC691.kite_repetition_exact
#print axioms third_pair
#print axioms fourth_pair_fails

end PC691IndependentAudit
end
