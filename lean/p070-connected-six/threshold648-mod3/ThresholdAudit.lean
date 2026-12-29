import Conjectures.ConnectedEdgePartitions

namespace ConnectedEdgePartitions

-- Controls for exact residue-zero scope; rejected guards are not nonexistence claims.
theorem residue0_boundary : Enough 648 := by unfold Enough; decide
theorem reject_before : ¬ Enough 645 := by unfold Enough; decide
theorem reject_649 : ¬ Enough 649 := by unfold Enough; decide
theorem reject_650 : ¬ Enough 650 := by unfold Enough; decide
theorem reject_541 : ¬ Enough 541 := by unfold Enough; decide
theorem reject_434 : ¬ Enough 434 := by unfold Enough; decide
theorem base_deficits : dBase 648 = 9 := by decide
theorem first_hubs : 3 * (rungs 648 0 0 + 1) + 4 ≤ 648 ∧
    3 * (rungs 648 0 1 + 1) + 4 ≤ 648 :=
  ⟨rungs_small residue0_boundary 0 0,rungs_small residue0_boundary 0 1⟩
theorem counterexample_648 : ¬ HasSPartition (bigGraph 648) 648 :=
  bigGraph_no_partition residue0_boundary
theorem count_648 : (bigGraph 648).edgeSet.ncard = 139320 :=
  bigGraph_card residue0_boundary
theorem edge_count_mod_obstruction (s : ℕ) (h : s % 3 ≠ 0) : ¬ 3 ∣ 2 * (215 * s) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

#check exists_cubic_graph_without_partition_ge648_mod3
#check exists_cubic_graph_without_partition
#check exists_cubic_graph_without_exact_partition
#check Setup.port_bound
#check Setup.residual_connected
#check Setup.block_unique
#check four_exceptions
#print axioms Horton.check0a
#print axioms Horton.check0b
#print axioms Horton.check1
#print axioms Horton.check2
#print axioms Horton.no_hamiltonian
#print axioms four_exceptions
#print axioms Table.fans_ok
#print axioms three_crossing
#print axioms cutThree
#print axioms Setup.exists_link_A
#print axioms Setup.port_bound_cross
#print axioms Setup.port_bound_gamma
#print axioms Setup.near_cycle_excluding
#print axioms Setup.port_bound
#print axioms Setup.inside_degree
#print axioms Setup.block_unique
#print axioms Setup.block_pair_saturation
#print axioms Setup.port_bound_gamma_local
#print axioms Setup.part_count
#print axioms Setup.residual_strict
#print axioms interior_two_links_one_internal
#print axioms outside_pair
#print axioms copy_exception_excluding
#print axioms four_exceptions_excluding
#print axioms neighbor_own_copy
#print axioms four_obstruction
#print axioms Setup.residual_connected
#print axioms Setup.exceptional_pair
#print axioms enough_of_ge
#print axioms deficit_spec
#print axioms deficit_sum
#print axioms deficit_ge_base
#print axioms deficit_size
#print axioms rungs_small
#print axioms bigGraph_card
#print axioms IsSPartition.exact
#print axioms bigGraph_no_partition
#print axioms exists_cubic_graph_without_partition
#print axioms exists_cubic_graph_without_partition_ge648_mod3
#print axioms exists_cubic_graph_without_exact_partition
#print axioms conjecture_false
#print axioms conjecture_false_all
#print axioms residue0_boundary
#print axioms reject_before
#print axioms reject_649
#print axioms reject_650
#print axioms reject_541
#print axioms reject_434
#print axioms base_deficits
#print axioms first_hubs
#print axioms counterexample_648
#print axioms count_648
#print axioms edge_count_mod_obstruction

end ConnectedEdgePartitions
