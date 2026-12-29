import Conjectures.ConnectedEdgePartitions

namespace ConnectedEdgePartitions

-- Explicit boundary/residue controls: these verify the construction guard,
-- not nonexistence of counterexamples below it.
theorem residue0_boundary : Enough 1206 := by unfold Enough; decide
theorem residue1_boundary : Enough 1072 := by unfold Enough; decide
theorem residue2_boundary : Enough 938 := by unfold Enough; decide
theorem uniform_boundary : Enough 1204 := by unfold Enough; decide
theorem reject_0_before : ¬ Enough 1203 := by unfold Enough; decide
theorem reject_1_before : ¬ Enough 1069 := by unfold Enough; decide
theorem reject_2_before : ¬ Enough 935 := by unfold Enough; decide
theorem base_deficits : dBase 1206 = 12 ∧ dBase 1072 = 11 ∧ dBase 938 = 10 := by decide
theorem first_hubs : 3 * (rungs 1072 0 0 + 1) + 7 ≤ 1072 ∧
    3 * (rungs 1072 0 1 + 1) + 7 ≤ 1072 :=
  ⟨rungs_small residue1_boundary 0 0,rungs_small residue1_boundary 0 1⟩

-- Concrete instances consume the fully native theorem without graph enumeration.
theorem counterexample_1072 : ¬ HasSPartition (bigGraph 1072) 1072 :=
  bigGraph_no_partition residue1_boundary
theorem counterexample_938 : ¬ HasSPartition (bigGraph 938) 938 :=
  bigGraph_no_partition residue2_boundary
theorem counterexample_1204 : ¬ HasSPartition (bigGraph 1204) 1204 :=
  bigGraph_no_partition uniform_boundary
theorem counterexample_1206 : ¬ HasSPartition (bigGraph 1206) 1206 :=
  bigGraph_no_partition residue0_boundary
theorem count_938 : (bigGraph 938).edgeSet.ncard = 250446 :=
  bigGraph_card residue2_boundary

theorem count_1204 : (bigGraph 1204).edgeSet.ncard = 321468 :=
  bigGraph_card uniform_boundary

theorem count_1072 : (bigGraph 1072).edgeSet.ncard = 286224 :=
  bigGraph_card residue1_boundary

#check exists_cubic_graph_without_partition_ge1204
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
#print axioms Setup.inside_degree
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
#print axioms exists_cubic_graph_without_partition_ge1204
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
#print axioms counterexample_1072
#print axioms counterexample_938
#print axioms counterexample_1204
#print axioms counterexample_1206
#print axioms count_938
#print axioms count_1204
#print axioms count_1072

end ConnectedEdgePartitions
