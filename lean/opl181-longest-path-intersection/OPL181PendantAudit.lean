import OPL181PendantTerminal

namespace OPL181

#print axioms tipVertex_injective
#print axioms pendant_vertex_card
#print axioms pendant_edge_card
#print axioms pendant_connected
#print axioms route_attachments_ne
#print axioms route1_ends
#print axioms route2_ends
#print axioms route3_ends
#print axioms route4_ends
#print axioms route5_ends
#print axioms route6_ends
#print axioms routeAt_ends
#print axioms pendant_route_project
#print axioms pendant_route_valid
#print axioms pendant_route_native
#print axioms pendant_route_contacts_old
#print axioms pendant_six_project
#print axioms pendant_six_count
#print axioms pendant_six_distinct
#print axioms pendant_six_valid
#print axioms pendant_six_empty
#print axioms pendant_walk_upper
#print axioms pendant_longest_attained
#print axioms pendant_native_longest_valid
#print axioms pendant_six_longest
#print axioms pendant_five_longest_common
#print axioms pendant_six_obstruction
#print axioms pendant_obstruction_minimum
#print axioms pendant_native_counterexample

example : Fintype.card (PendantVertex 0)=192 := by
  simpa using pendant_vertex_card 0

example : Fintype.card (PendantVertex 2)=198 := by
  simpa using pendant_vertex_card 2

example : @Fintype.card ↥(pendantGraph 1).edgeSet (pendantEdgeFintype 1)=203 := by
  simpa using pendant_edge_card 1

example : (pendantGraph 2).Connected := pendant_connected 2

example :
    ∃ a b : PendantVertex 2, ∃ w : (pendantGraph 2).Walk a b,
      w.IsPath ∧ w.length=142 := by
  simpa using pendant_longest_attained 2

example : IsLeast {k : Nat | PendantLongestObstruction 2 k} 6 :=
  pendant_obstruction_minimum 2

end OPL181
