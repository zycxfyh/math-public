import OPL181ExpandedNativeTerminal

namespace OPL181

#print axioms chain_coordinate_reachable
#print axioms chain_last_reachable
#print axioms connected_chain_endpoints
#print axioms core_root_reachable
#print axioms expanded_root_reachable
#print axioms expanded_connected
#print axioms native_walk_upper
#print axioms native_list_lift
#print axioms support_138_longest
#print axioms native_walk_138_exists
#print axioms native_longest_support_valid
#print axioms native_six_longest
#print axioms native_five_longest_common
#print axioms concrete_six_native_obstruction
#print axioms native_obstruction_minimum
#print axioms expanded_native_counterexample

example : expandedGraph.Reachable (liftCV 0) (liftIV 173) := expanded_root_reachable _

example : ∃ a b : ExpandedVertex, ∃ w : expandedGraph.Walk a b, w.IsPath ∧ w.length=138 :=
  native_walk_138_exists

example : NativeLongestSupport concreteRoute1 :=
  support_138_longest _ concreteRoute1_nodup concreteRoute1_chain concreteRoute1_length

private theorem apEdge : expandedGraph.Adj (liftCV 0) (liftCV 14) :=
  ⟨2,0,by decide,Or.inl ⟨by decide,by decide⟩⟩

def returnFixture : expandedGraph.Walk (liftCV 0) (liftCV 0) :=
  .cons apEdge (.cons (expanded_adj_symm apEdge) .nil)

example : ¬returnFixture.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  decide

example : NativeLongestObstruction 6 := concrete_six_native_obstruction

end OPL181
