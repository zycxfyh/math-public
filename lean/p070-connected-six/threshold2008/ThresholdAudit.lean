import Conjectures.ConnectedEdgePartitions

namespace ConnectedEdgePartitions

-- Explicit boundary/residue controls: these verify the construction guard,
-- not nonexistence of counterexamples below it.
theorem residue0_boundary : Enough 2010 := by unfold Enough; decide
theorem residue1_boundary : Enough 1474 := by unfold Enough; decide
theorem residue2_boundary : Enough 1742 := by unfold Enough; decide
theorem uniform_boundary : Enough 2008 := by unfold Enough; decide
theorem reject_0_before : ¬ Enough 2007 := by unfold Enough; decide
theorem reject_1_before : ¬ Enough 1471 := by unfold Enough; decide
theorem reject_2_before : ¬ Enough 1739 := by unfold Enough; decide
theorem base_deficits : dBase 2010 = 18 ∧ dBase 1474 = 14 ∧ dBase 1742 = 16 := by decide
theorem first_hubs : 3 * (rungs 1474 0 0 + 1) + 10 ≤ 1474 ∧
    3 * (rungs 1474 0 1 + 1) + 10 ≤ 1474 :=
  ⟨rungs_small residue1_boundary 0 0,rungs_small residue1_boundary 0 1⟩

-- Concrete instances consume the fully native theorem without graph enumeration.
theorem counterexample_1474 : ¬ HasSPartition (bigGraph 1474) 1474 :=
  bigGraph_no_partition residue1_boundary
theorem counterexample_1742 : ¬ HasSPartition (bigGraph 1742) 1742 :=
  bigGraph_no_partition residue2_boundary
theorem counterexample_2008 : ¬ HasSPartition (bigGraph 2008) 2008 :=
  bigGraph_no_partition uniform_boundary
theorem counterexample_2010 : ¬ HasSPartition (bigGraph 2010) 2010 :=
  bigGraph_no_partition residue0_boundary
theorem count_1474 : (bigGraph 1474).edgeSet.ncard = 393558 :=
  bigGraph_card residue1_boundary

#check exists_cubic_graph_without_partition_ge2008
#check exists_cubic_graph_without_partition
#check exists_cubic_graph_without_exact_partition
#check Setup.port_bound
#check Setup.link_connected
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
#print axioms Setup.port_bound
#print axioms Setup.block_unique
#print axioms Setup.link_connected
#print axioms Setup.exists_near_cycle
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
#print axioms exists_cubic_graph_without_partition_ge2008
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
#print axioms counterexample_1474
#print axioms counterexample_1742
#print axioms counterexample_2008
#print axioms counterexample_2010
#print axioms count_1474

end ConnectedEdgePartitions
