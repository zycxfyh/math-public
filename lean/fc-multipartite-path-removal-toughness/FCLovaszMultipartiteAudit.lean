import FCLovaszMultipartiteEight
open FCLovaszMultipartite

example : IsKConnected graph6 4 := graph6_four_connected
example : ¬ ∃ P : graph6.Walk 0 1,
    P.IsPath ∧ IsKConnected (graph6.induce {v | v ∉ P.support}) 2 :=
  graph6_no_removable_path
example : (outside label6 0).card = 4 := by unfold outside label6; decide +kernel

example : IsKConnected graph8 5 := graph8_five_connected
example : ¬ ∃ P : graph8.Walk 0 1,
    P.IsPath ∧ IsKConnected (graph8.induce {v | v ∉ P.support}) 3 :=
  graph8_no_removable_path

#print axioms graph8_five_connected
#print axioms graph8_no_removable_walk
#print axioms graph8_no_removable_path
#print axioms exact_multipartite_connected
#print axioms exact_after_removal
#print axioms outside_rem_card
#print axioms deletion_upper
#print axioms deletion_obstruction
#print axioms no_removable_walk
#print axioms graph6_four_connected
#print axioms graph6_no_removable_walk
#print axioms graph6_no_removable_path
