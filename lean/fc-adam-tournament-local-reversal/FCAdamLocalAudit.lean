import FCAdamLocalOriginal

open FCAdamLocal

def demoTriangle : Digraph (Fin 3) where
  Adj i j := j=i+1

example : numDirectedCycles (reverseArc demoTriangle 0 1) < numDirectedCycles demoTriangle := by
  apply local_tournament demoTriangle
    (by unfold IsTournament demoTriangle; decide +kernel) (w:=2)
  all_goals first | (unfold demoTriangle; decide +kernel) | decide +kernel

example : numDirectedCycles (reverseArc (oneEdge 0 1) 0 1) =
    numDirectedCycles (oneEdge 0 1) := transitive_pair_equal

#print axioms twist_valid
#print axioms move_injOn
#print axioms omitted
#print axioms triangle_cycle
#print axioms local_cycle_nonincrease
#print axioms local_cycle_strict
#print axioms local_oriented_reversal
#print axioms local_tournament
#print axioms oneEdge_zero
#print axioms transitive_pair_equal
