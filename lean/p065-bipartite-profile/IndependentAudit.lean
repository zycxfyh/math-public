import ProfileBipartite
open SimpleGraph SparsePartition

#print axioms SparsePartition.q_strict
#print axioms SparsePartition.delta_second
#print axioms SparsePartition.central_exchange
#print axioms SparsePartition.tail_exchange
#print axioms SparsePartition.exists_optimal
#print axioms SparsePartition.optimal_pair
#print axioms SparsePartition.low_high_excluded
#print axioms SparsePartition.central_pair_excluded
#print axioms SparsePartition.tail_pair_close
#print axioms SparsePartition.complement_optimal
#print axioms SparsePartition.trim
#print axioms SparsePartition.residual_small
#print axioms SparsePartition.low_central_unique
#print axioms SparsePartition.low_tail_close
#print axioms SparsePartition.low_candidate_of_optimal
#print axioms SparsePartition.low_candidate_realized
#print axioms SparsePartition.candidate_of_optimal
#print axioms SparsePartition.candidate_realized
#print axioms SparsePartition.exact_minimum
#print axioms SparsePartition.balanced_parameters_unique
#print axioms SparsePartition.crossEdge_injective
#print axioms SparsePartition.crossEdge_range
#print axioms SparsePartition.complete_part_edges
#print axioms SparsePartition.complete_quota
#print axioms SparsePartition.quota_map
#print axioms SparsePartition.quota_balanced
#print axioms SparsePartition.original_complete_bipartite_exact
#print axioms SparsePartition.values_iff
#print axioms SparsePartition.linear_candidate_bound
#print axioms SparsePartition.native_minimum
#print axioms SparsePartition.native_maximum
#print axioms SparsePartition.graphCost_mono
#print axioms SparsePartition.original_bipartite_maximum

#check SparsePartition.original_bipartite_maximum
#check SparsePartition.native_minimum
#check SparsePartition.linear_candidate_bound

/-- A fresh actual native graph import: K_{4,14} has a balanced bisection
    whose squared cost is 388, and every balanced bisection has cost at
    least 388. -/
theorem native_control_K4_14 :
    (∃ p : Fin 4 ⊕ Fin 14→Fin 2, balanced 9 p ∧
      graphCost (completeBipartiteGraph (Fin 4) (Fin 14)) p=388) ∧
    ∀ p : Fin 4 ⊕ Fin 14→Fin 2, balanced 9 p →
      388≤graphCost (completeBipartiteGraph (Fin 4) (Fin 14)) p := by
  obtain ⟨c,hc,hp,hall⟩ := native_minimum (k:=2) (m:=9) (a:=4) (by decide) (by decide) (by decide)
  have he : minimumValue 2 9 4=some 388 := by decide
  rw [he] at hc
  have hh := Option.some.inj hc
  subst c
  exact ⟨hp,hall⟩
#print axioms native_control_K4_14

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

example : maximumValue 3 6=some 81 := by decide
example : ¬ (maximumValue 4 6=some 81) := by decide
example : minimumValue 3 6 19=none := by decide
example : minimumValue 2 9 4=some 388 := by decide
