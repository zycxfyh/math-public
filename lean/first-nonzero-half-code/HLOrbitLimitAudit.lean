import HLOrbitLimitBounds
open Filter Set Topology
open HLHalf.Round HLHalf.TupleLimit HLHalf.LimitBounds
#print axioms compact_box
#print axioms size_bounded_compact
#print axioms l1_eq_zero_iff
#print axioms signedL1_eq_zero_iff
#print axioms tendsto_l1
#print axioms tendsto_signedL1
#print axioms limit_nonneg
#print axioms rounded_family_compact
#print axioms limit_origin
#print axioms rounded_limit_bounds
#print axioms common_rounded_limit
example : IsCompact (Set.pi Set.univ (fun _ : Fin 0 => Set.Icc (-1:ℝ) 1)) := compact_box 1
example : signedL1 (fun _ : Fin 2 => (1:ℝ))
    (fun i : Fin 2 => if i.val = 0 then (1:ℝ) else -1) = 2 := by
  norm_num [signedL1,l1,Fin.sum_univ_two]
-- A bottom filter would incorrectly permit any claimed limit.
example : Tendsto (fun _ : ℕ => (0:ℝ)) (⊥ : Filter ℕ) (𝓝 (-1:ℝ)) ∧ (-1:ℝ) < 0 := by
  constructor
  · simp
  · norm_num
