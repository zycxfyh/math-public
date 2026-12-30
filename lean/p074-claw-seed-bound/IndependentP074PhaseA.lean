import P074K5Seed
namespace P074
#print axioms boundary_extend
#print axioms absorb_one
#print axioms k5Block0
#print axioms k5Block1
#print axioms k5Block2
#print axioms k5_connected
#print axioms clique6_connected
#print axioms k5WrongMask
example : ZThreeConnectedOn (SimpleGraph.completeGraph (Fin 5)) Finset.univ := k5_connected
example : divOn Finset.univ (k5Assignment 77) 0 ≠ 0 := k5WrongMask
end P074
