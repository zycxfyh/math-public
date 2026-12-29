import Conjectures.ConnectedEdgePartitions

namespace ConnectedEdgePartitions

-- Explicit boundary/residue controls: these verify the construction guard,
-- not nonexistence of counterexamples below it.
theorem residue0_boundary : Enough 804 := by unfold Enough; decide
theorem residue1_boundary : Enough 670 := by unfold Enough; decide
theorem residue2_boundary : Enough 536 := by unfold Enough; decide
theorem uniform_boundary : Enough 802 := by unfold Enough; decide
theorem reject_0_before : ¬ Enough 801 := by unfold Enough; decide
theorem reject_1_before : ¬ Enough 667 := by unfold Enough; decide
theorem reject_2_before : ¬ Enough 533 := by unfold Enough; decide
theorem base_deficits : dBase 804 = 9 ∧ dBase 670 = 8 ∧ dBase 536 = 7 := by decide
theorem first_hubs : 3 * (rungs 670 0 0 + 1) + 4 ≤ 670 ∧
    3 * (rungs 670 0 1 + 1) + 4 ≤ 670 :=
  ⟨rungs_small residue1_boundary 0 0,rungs_small residue1_boundary 0 1⟩

-- Concrete instances consume the fully native theorem without graph enumeration.
theorem counterexample_670 : ¬ HasSPartition (bigGraph 670) 670 :=
  bigGraph_no_partition residue1_boundary
theorem counterexample_536 : ¬ HasSPartition (bigGraph 536) 536 :=
  bigGraph_no_partition residue2_boundary
theorem counterexample_802 : ¬ HasSPartition (bigGraph 802) 802 :=
  bigGraph_no_partition uniform_boundary
theorem counterexample_804 : ¬ HasSPartition (bigGraph 804) 804 :=
  bigGraph_no_partition residue0_boundary
theorem count_536 : (bigGraph 536).edgeSet.ncard = 143112 :=
  bigGraph_card residue2_boundary

theorem count_802 : (bigGraph 802).edgeSet.ncard = 214134 :=
  bigGraph_card uniform_boundary

theorem count_670 : (bigGraph 670).edgeSet.ncard = 178890 :=
  bigGraph_card residue1_boundary

#check exists_cubic_graph_without_partition_ge802
#check exists_cubic_graph_without_partition
#check exists_cubic_graph_without_exact_partition
#check Setup.port_bound
#check Setup.residual_connected
#check Setup.block_unique
#check five_exceptions
#print axioms Horton.check0a
#print axioms Horton.check0b
#print axioms Horton.check1
#print axioms Horton.check2
#print axioms Horton.no_hamiltonian
#print axioms five_exceptions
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
#print axioms five_exceptions_excluding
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
#print axioms exists_cubic_graph_without_partition_ge802
#print axioms exists_cubic_graph_without_exact_partition
#print axioms conjecture_false
#print axioms conjecture_false_all
#print axioms residue0_boundary
#print axioms residue1_boundary
#print axioms residue2_boundary
#print axioms uniform_boundary
#print axioms reject_0_before
#print axioms reject_1_before
#print axioms reject_2_before
#print axioms base_deficits
#print axioms first_hubs
#print axioms counterexample_670
#print axioms counterexample_536
#print axioms counterexample_802
#print axioms counterexample_804
#print axioms count_536
#print axioms count_802
#print axioms count_670

end ConnectedEdgePartitions
