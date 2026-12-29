import Conjectures.ConnectedEdgePartitions
namespace ConnectedEdgePartitions

-- Guards only; rejecting them does not rule out other counterexample constructions.
theorem residue0_boundary : Enough 498 := by unfold Enough; decide
theorem residue1_boundary : Enough 415 := by unfold Enough; decide
theorem residue2_boundary : Enough 581 := by unfold Enough; decide
theorem uniform_boundary : Enough 579 := by unfold Enough; decide
theorem reject_495 : ¬ Enough 495 := by unfold Enough; decide
theorem reject_412 : ¬ Enough 412 := by unfold Enough; decide
theorem reject_578 : ¬ Enough 578 := by unfold Enough; decide
theorem base_deficits : dBase 498 = 9 ∧ dBase 415 = 8 ∧ dBase 581 = 10 := by decide
theorem first_hubs : 3 * (rungs 581 0 0 + 1) + 4 ≤ 581 ∧
    3 * (rungs 581 0 1 + 1) + 4 ≤ 581 :=
  ⟨rungs_small residue2_boundary 0 0,rungs_small residue2_boundary 0 1⟩
theorem counterexample_415 : ¬ HasSPartition (bigGraph 415) 415 := bigGraph_no_partition residue1_boundary
theorem counterexample_498 : ¬ HasSPartition (bigGraph 498) 498 := bigGraph_no_partition residue0_boundary
theorem counterexample_579 : ¬ HasSPartition (bigGraph 579) 579 := bigGraph_no_partition uniform_boundary
theorem counterexample_581 : ¬ HasSPartition (bigGraph 581) 581 := bigGraph_no_partition residue2_boundary
theorem count_415 : (bigGraph 415).edgeSet.ncard = 68475 := bigGraph_card residue1_boundary
theorem count_498 : (bigGraph 498).edgeSet.ncard = 82170 := bigGraph_card residue0_boundary
theorem count_579 : (bigGraph 579).edgeSet.ncard = 95535 := bigGraph_card uniform_boundary
theorem count_581 : (bigGraph 581).edgeSet.ncard = 95865 := bigGraph_card residue2_boundary
theorem edge_count_mod_compatible (s : ℕ) : 3 ∣ 2 * (165*s) := by omega

#check exists_cubic_graph_without_partition_ge579
#check exists_cubic_graph_without_partition
#check exists_cubic_graph_without_exact_partition
#check Setup.near_cycle_low8
#check three_obstruction
#print axioms Horton.check0a
#print axioms Horton.check0b
#print axioms Horton.check1
#print axioms Horton.check2
#print axioms Horton.no_hamiltonian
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
#print axioms exists_cubic_graph_without_partition_ge579
#print axioms exists_cubic_graph_without_exact_partition
#print axioms conjecture_false
#print axioms conjecture_false_all
#print axioms residue0_boundary
#print axioms residue1_boundary
#print axioms residue2_boundary
#print axioms uniform_boundary
#print axioms reject_495
#print axioms reject_412
#print axioms reject_578
#print axioms base_deficits
#print axioms first_hubs
#print axioms counterexample_415
#print axioms counterexample_498
#print axioms counterexample_579
#print axioms counterexample_581
#print axioms count_415
#print axioms count_498
#print axioms count_579
#print axioms count_581
#print axioms edge_count_mod_compatible

end ConnectedEdgePartitions

