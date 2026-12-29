import Conjectures.ConnectedEdgePartitions
namespace ConnectedEdgePartitions

-- Guards only; rejecting them does not rule out other counterexample constructions.
theorem residue0_boundary : Enough 462 := by unfold Enough; decide
theorem residue1_boundary : Enough 385 := by unfold Enough; decide
theorem residue2_boundary : Enough 539 := by unfold Enough; decide
theorem uniform_boundary : Enough 537 := by unfold Enough; decide
theorem reject_459 : ¬ Enough 459 := by unfold Enough; decide
theorem reject_382 : ¬ Enough 382 := by unfold Enough; decide
theorem reject_536 : ¬ Enough 536 := by unfold Enough; decide
theorem base_deficits : dBase 462 = 9 ∧ dBase 385 = 8 ∧ dBase 539 = 10 := by decide
theorem first_hubs : 3 * (rungs 539 0 0 + 1) + 4 ≤ 539 ∧
    3 * (rungs 539 0 1 + 1) + 4 ≤ 539 :=
  ⟨rungs_small residue2_boundary 0 0,rungs_small residue2_boundary 0 1⟩
theorem counterexample_385 : ¬ HasSPartition (bigGraph 385) 385 := bigGraph_no_partition residue1_boundary
theorem counterexample_462 : ¬ HasSPartition (bigGraph 462) 462 := bigGraph_no_partition residue0_boundary
theorem counterexample_537 : ¬ HasSPartition (bigGraph 537) 537 := bigGraph_no_partition uniform_boundary
theorem counterexample_539 : ¬ HasSPartition (bigGraph 539) 539 := bigGraph_no_partition residue2_boundary
theorem count_385 : (bigGraph 385).edgeSet.ncard = 58905 := bigGraph_card residue1_boundary
theorem count_462 : (bigGraph 462).edgeSet.ncard = 70686 := bigGraph_card residue0_boundary
theorem count_537 : (bigGraph 537).edgeSet.ncard = 82161 := bigGraph_card uniform_boundary
theorem count_539 : (bigGraph 539).edgeSet.ncard = 82467 := bigGraph_card residue2_boundary
theorem edge_count_mod_compatible (s : ℕ) : 3 ∣ 2 * (153*s) := by omega

#check exists_cubic_graph_without_partition_ge537
#check exists_cubic_graph_without_partition
#check exists_cubic_graph_without_exact_partition
#check Setup.near_cycle_low8
#check three_obstruction
#print axioms Georges.check_sound
#print axioms Georges.checkLeft
#print axioms Georges.checkRight
#print axioms Georges.center_check
#print axioms Georges.union_cut
#print axioms Georges.no_hamiltonian
#print axioms three_exceptions
#print axioms Table.fans_ok
#print axioms three_crossing
#print axioms cutThree
#print axioms Setup.exists_link_A
#print axioms Setup.port_bound_cross
#print axioms Setup.port_bound_gamma
#print axioms Setup.port_bound
#print axioms Setup.inside_degree
#print axioms Setup.block_unique
#print axioms Setup.block_pair_saturation
#print axioms Setup.port_bound_gamma_local
#print axioms Setup.part_count
#print axioms Setup.residual_strict
#print axioms Setup.residual_connected
#print axioms Setup.exceptional_pair
#print axioms Setup.near_cycle_low8
#print axioms copy_sizes
#print axioms copy_A_closed
#print axioms copy_degree_boundary
#print axioms zero_not_sole_bad
#print axioms three_zero_obstruction
#print axioms leaf_obstruction
#print axioms three_obstruction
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
#print axioms exists_cubic_graph_without_partition_ge537
#print axioms exists_cubic_graph_without_exact_partition
#print axioms conjecture_false
#print axioms conjecture_false_all
#print axioms residue0_boundary
#print axioms residue1_boundary
#print axioms residue2_boundary
#print axioms uniform_boundary
#print axioms reject_459
#print axioms reject_382
#print axioms reject_536
#print axioms base_deficits
#print axioms first_hubs
#print axioms counterexample_385
#print axioms counterexample_462
#print axioms counterexample_537
#print axioms counterexample_539
#print axioms count_385
#print axioms count_462
#print axioms count_537
#print axioms count_539
#print axioms edge_count_mod_compatible

end ConnectedEdgePartitions

