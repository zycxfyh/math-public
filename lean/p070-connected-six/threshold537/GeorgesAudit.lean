import GeorgesTerminal
namespace ConnectedEdgePartitions.Georges
set_option maxRecDepth 4000
set_option maxHeartbeats 0

theorem endpoint_bipartite : ∀ e : Fin 75, eu e < 25 ∧ 25 ≤ ev e ∧ ev e < 50 := by decide +kernel
theorem incidence_ok : ∀ (j : Fin 50) (k : Fin 3), inc j k < 75 ∧
    (eu (inc j k) = j ∨ ev (inc j k) = j) := by decide +kernel
theorem simple_edges : ∀ e e' : Fin 75,
    eu e = eu e' → ev e = ev e' → e = e' := by decide +kernel
theorem reject_root_degree_leaf : check leftOutcome (.v 0) 0 0 = false := by decide +kernel
theorem reject_empty_cut : check leftOutcome (.s 0) 0 0 = false := by decide +kernel
theorem reject_unassigned_degree_leaf : check leftOutcome (.v 1) 0 0 = false := by decide +kernel

#check DegTwo
#check CutEdge
#check no_hamiltonian
#print axioms check_sound
#print axioms checkLeft
#print axioms checkRight
#print axioms left_mode
#print axioms right_mode
#print axioms center_check
#print axioms union_cut
#print axioms fixedA
#print axioms fixedB
#print axioms fixedC
#print axioms fixedD
#print axioms no_hamiltonian
#print axioms endpoint_bipartite
#print axioms incidence_ok
#print axioms simple_edges
#print axioms reject_root_degree_leaf
#print axioms reject_empty_cut
#print axioms reject_unassigned_degree_leaf
end ConnectedEdgePartitions.Georges
