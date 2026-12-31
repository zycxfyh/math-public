/- STATIC direct finite controls; no graph-wide claim.
   These missing sets occur in C6 with extra vertices
   0→u→1,2 and 3→v→4,5 (m=5; see paper), so the L>=7
   assumption in two_large_missing_impossible cannot be erased. -/
import FCSullivanLocalEdges
namespace FCSullivanLocal

def sixMissingA : Finset (Fin 6) := {3,4,5}
def sixMissingB : Finset (Fin 6) := {0,1,2}
theorem six_missing_disjoint : Disjoint sixMissingA sixMissingB := by decide +kernel
theorem six_missing_sizes :
    sixMissingA.card = 3 ∧ sixMissingB.card = 3 := by decide +kernel

def cycle7Edges : List (Fin 8 × Fin 8) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0),(0,7),(7,1),(7,2)]
def cycle6TwoEdges : List (Fin 8 × Fin 8) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6),(6,1),(6,2),(3,7),(7,4),(7,5)]
def nonNeighbors8 (E : List (Fin 8 × Fin 8)) (v : Fin 8) : Finset (Fin 8) :=
  Finset.univ.filter (fun w => w ≠ v ∧ !(E.contains (v,w)) = true ∧ !(E.contains (w,v)) = true)
theorem cycle7_cap :
    ∀ v : Fin 8, (nonNeighbors8 cycle7Edges v).card ≤ 5 := by decide +kernel
theorem cycle6_two_cap :
    ∀ v : Fin 8, (nonNeighbors8 cycle6TwoEdges v).card = 4 := by decide +kernel
theorem cycle6_two_real_missing :
    nonNeighbors8 cycle6TwoEdges 6 = ({3,4,5,7} : Finset (Fin 8)) ∧
    nonNeighbors8 cycle6TwoEdges 7 = ({0,1,2,6} : Finset (Fin 8)) := by decide +kernel

#print axioms mixed_card_le_three
#print axioms mixed_missing_lower
#print axioms spare_after_mixed
#print axioms two_large_missing_impossible
#print axioms long_distance_two_successors
#print axioms cycle_mixed_card
#print axioms no_backward_exterior_edge
#print axioms mutual_reach_equal_level
#print axioms impossible_mixed_cross

end FCSullivanLocal
