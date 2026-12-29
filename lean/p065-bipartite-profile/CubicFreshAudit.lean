import ProfileCubicTerminal
import ProfileRealPowerNorm

namespace SparsePartition.RealPower

/-- The exact powered optimum of the original literal balanced partition problem,
    realized by the central complete bipartite graph. -/
theorem cubic_original_graph_exact {m : ℕ} (hm : 2≤m) (h : m%2=0 ∨ 622≤m) :
    (∀ a≤3*m,∀ G : SimpleGraph (Fin a ⊕ Fin (3*m-a)),
      G≤completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ∃ q : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m q ∧ graphCost 3 G q≤threeCenterCap 3 m) ∧
    (∃ q : Fin (m+m/2) ⊕ Fin (3*m-(m+m/2))→Fin 3, balanced m q ∧
      graphCost 3 (completeBipartiteGraph (Fin (m+m/2)) (Fin (3*m-(m+m/2)))) q=threeCenterCap 3 m) ∧
    ∀ q : Fin (m+m/2) ⊕ Fin (3*m-(m+m/2))→Fin 3, balanced m q →
      threeCenterCap 3 m≤graphCost 3 (completeBipartiteGraph (Fin (m+m/2)) (Fin (3*m-(m+m/2)))) q := by
  have he : maximumValue 3 3 m=some (threeCenterCap 3 m) := by
    rcases h with h|h
    · exact cubic_even_exact hm h
    · exact cubic_from622_exact h
  obtain ⟨c,hc,hu,_⟩ := original_bipartite_maximum (k:=3) (p:=3) (by omega : 0<m) (by norm_num)
  have hc' := Option.some.inj (hc.symm.trans he)
  subst c
  obtain ⟨d,hd,hex,hall⟩ := native_minimum (k:=3) (p:=3) (a:=m+m/2)
    (by omega : 0<m) (by norm_num) (by omega)
  have hd' := Option.some.inj (hd.symm.trans (cubic_center_exact hm))
  subst d
  exact ⟨hu,hex,hall⟩

theorem cubic_original_621_adverse :
    ∀ q : Fin 384 ⊕ Fin (3*621-384)→Fin 3, balanced 621 q →
      threeCenterCap 3 621<graphCost 3 (completeBipartiteGraph (Fin 384) (Fin (3*621-384))) q := by
  obtain ⟨c,hc,_,hall⟩ := native_minimum (k:=3) (p:=3) (m:=621) (a:=384)
     (by decide) (by norm_num) (by decide)
  have hc' := Option.some.inj (hc.symm.trans cube621_original_minimum)
  subst c
  intro q hq
  apply lt_of_lt_of_le _ (hall q hq)
  norm_num [threeCenterCap,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

-- Positive and adversarial controls in a fresh consumer.
example : maximumValue 3 3 2=some (threeCenterCap 3 2) :=
  cubic_even_exact (by decide) (by decide)
example : maximumValue 3 3 622=some (threeCenterCap 3 622) :=
  cubic_from622_exact (by decide)
example : ¬ (∀ m≥621,maximumValue 3 3 m=some (threeCenterCap 3 m)) := by
  rw [cubic_central_tail_iff]
  decide
example : minimumValue 3 3 621 384≠some (threeCenterCap 3 621) := by
  rw [cube621_original_minimum]
  norm_num [threeCenterCap,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
example : ¬ cubicCrossControl 621 384 := by
  intro h
  exact cubic_621_not_central (cubicCrossControl_max h)

#check cubic_original_graph_exact
#check cubic_original_621_adverse
#check cubic_central_tail_iff
#check original_norm_maximum

#print axioms low_two_row_extract
#print axioms low_two_balanced_cube_candidate
#print axioms cubic_central_exact
#print axioms two_balanced_cube_monotone
#print axioms two_balanced_center_eq
#print axioms cubic_center_exact
#print axioms cubicCrossControl
#print axioms cubicCrossControl_max
#print axioms cubicEvenCut
#print axioms cubicEvenCut_valid
#print axioms cubic_even_small
#print axioms cubic_center_lower_even
#print axioms cubic_quarter_tangent_lower
#print axioms quarter_grid_dist
#print axioms cubic_center_lower_general
#print axioms cubic_outer_split_bound
#print axioms rounding_error_mono
#print axioms cubic_even_large
#print axioms cubic_all_large
#print axioms cubicOddCut
#print axioms cubicOddCut_valid
#print axioms cubic_odd_bridge
#print axioms cubicOuterScore
#print axioms cubic_rounded_candidate
#print axioms cubic_outer_candidate
#print axioms cubic_balanced_step
#print axioms cubic_balanced_mono
#print axioms cubic_outer_cross_bound
#print axioms cubic_global_from_outer
#print axioms cubicPairPoly
#print axioms cubic_pair_identity
#print axioms cubic_pair_poly_anti
#print axioms rounded_pair_product
#print axioms twoBalancedCube
#print axioms two_balanced_cube_lower
#print axioms two_low_trim_lower
#print axioms cubicDD
#print axioms cubic_D_deriv
#print axioms cubic_DD_bound
#print axioms cubic_D_growth
#print axioms cubicModified
#print axioms cubicModifiedD
#print axioms cubicModified_deriv
#print axioms cubicModifiedD_anti
#print axioms cubic_taylor_upper
#print axioms cubic_rounded_three_upper
#print axioms cube621RowCheck
#print axioms cube621_shard_0
#print axioms cube621_shard_1
#print axioms cube621_shard_2
#print axioms cube621_shard_3
#print axioms cube621_shard_4
#print axioms cube621_shard_5
#print axioms cube621_shard_6
#print axioms cube621_shard_7
#print axioms cube621_shard_8
#print axioms cube621_shard_9
#print axioms cube621_shard_10
#print axioms cube621_shard_11
#print axioms cube621_shard_12
#print axioms cube621_shard_13
#print axioms cube621_shard_14
#print axioms cube621_shard_15
#print axioms cube621_shard_16
#print axioms cube621_shard_17
#print axioms cube621_shard_18
#print axioms cube621_shard_19
#print axioms cube621_rows_all
#print axioms cube621_original_minimum
#print axioms cubic_621_not_central
#print axioms cubic_even_exact
#print axioms cubic_from622_exact
#print axioms cubic_central_tail_iff
#print axioms cubic_original_graph_exact
#print axioms cubic_original_621_adverse
end SparsePartition.RealPower
