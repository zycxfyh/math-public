import P074FlowAudit
namespace P074
#check order_ge55_original_z3_connected
#print axioms divergence_total_zero
#print axioms boundary_extend
#print axioms absorb_one
#print axioms k5Block0
#print axioms k5Block1
#print axioms k5Block2
#print axioms k5_connected
#print axioms clique6_connected
#print axioms exterior_triangle_free
#print axioms exterior_exact_degrees
#print axioms exterior_fiber
#print axioms exterior_closed_even
#print axioms even_cycle_signs
#print axioms exterior_even_rim
#print axioms absorb_even_rim
#print axioms k6_seed_boundary_connected
#print axioms order_ge55_boundary_connected
#print axioms orientation_exists
#print axioms boundary_orientation_iff
#print axioms order_ge55_original_z3_connected
#print axioms complete55_actual_z3
#print axioms cluster56_not_boundary_connected
#print axioms cluster56_no_original_z3
#print axioms k5WrongMask
#print axioms odd_three_negative
example : ∃ A,ExactOrientation (SimpleGraph.completeGraph (Fin 55)) Finset.univ A ∧ OrientedBoundaryConnected Finset.univ A := complete55_actual_z3
example : ¬ZThreeConnectedOn cluster56 Finset.univ := cluster56_not_boundary_connected
example : divOn Finset.univ (k5Assignment 77) 0≠0 := k5WrongMask
example : ¬ ∃ s : Fin 3 → Three,(∀ i,s i≠0) ∧ ∀ i,(0:Three)≠s i-s (predCyclic (by decide) i) := odd_three_negative
end P074
