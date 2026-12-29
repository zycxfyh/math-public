import Conjectures.ConnectedEdgePartitions

namespace ConnectedEdgePartitions

-- Exact boundary/residue controls, not nonexistence claims below the guard.
theorem residue0_boundary : Enough 660 := by unfold Enough; decide
theorem residue1_boundary : Enough 550 := by unfold Enough; decide
theorem residue2_boundary : Enough 440 := by unfold Enough; decide
theorem uniform_boundary : Enough 658 := by unfold Enough; decide
theorem reject_657 : ¬ Enough 657 := by unfold Enough; decide
theorem reject_547 : ¬ Enough 547 := by unfold Enough; decide
theorem reject_437 : ¬ Enough 437 := by unfold Enough; decide
theorem base_deficits : dBase 660 = 9 ∧ dBase 550 = 8 ∧ dBase 440 = 7 := by decide
theorem first_hubs : 3 * (rungs 550 0 0 + 1) + 4 ≤ 550 ∧
    3 * (rungs 550 0 1 + 1) + 4 ≤ 550 :=
  ⟨rungs_small residue1_boundary 0 0,rungs_small residue1_boundary 0 1⟩
theorem counterexample_440 : ¬ HasSPartition (bigGraph 440) 440 := bigGraph_no_partition residue2_boundary
theorem counterexample_550 : ¬ HasSPartition (bigGraph 550) 550 := bigGraph_no_partition residue1_boundary
theorem counterexample_658 : ¬ HasSPartition (bigGraph 658) 658 := bigGraph_no_partition uniform_boundary
theorem counterexample_660 : ¬ HasSPartition (bigGraph 660) 660 := bigGraph_no_partition residue0_boundary
theorem count_440 : (bigGraph 440).edgeSet.ncard = 96360 := bigGraph_card residue2_boundary
theorem count_550 : (bigGraph 550).edgeSet.ncard = 120450 := bigGraph_card residue1_boundary
theorem count_658 : (bigGraph 658).edgeSet.ncard = 144102 := bigGraph_card uniform_boundary
theorem count_660 : (bigGraph 660).edgeSet.ncard = 144540 := bigGraph_card residue0_boundary
theorem edge_count_mod_compatible (s : ℕ) : 3 ∣ 2 * (219*s) := by omega

#check exists_cubic_graph_without_partition_ge658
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
#print axioms exists_cubic_graph_without_partition_ge658
#print axioms exists_cubic_graph_without_exact_partition
#print axioms conjecture_false
#print axioms conjecture_false_all
#print axioms residue0_boundary
#print axioms residue1_boundary
#print axioms residue2_boundary
#print axioms uniform_boundary
#print axioms reject_657
#print axioms reject_547
#print axioms reject_437
#print axioms base_deficits
#print axioms first_hubs
#print axioms counterexample_440
#print axioms counterexample_550
#print axioms counterexample_658
#print axioms counterexample_660
#print axioms count_440
#print axioms count_550
#print axioms count_658
#print axioms count_660
#print axioms edge_count_mod_compatible

end ConnectedEdgePartitions
