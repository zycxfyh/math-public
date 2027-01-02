import Q810Endpoint

namespace Q810
open SimpleGraph

theorem pair_top_control :
    connected (⊤ : SimpleGraph (Fin 2)) (Query.endpoints 0 1 (by decide) ∅) := by
  apply (connected_pair (⊤ : SimpleGraph (Fin 2)) 0 1 (by decide)).mpr
  change (0 : Fin 2) ≠ 1
  decide

theorem pair_bot_control :
    ¬ connected (⊥ : SimpleGraph (Fin 2)) (Query.endpoints 0 1 (by decide) ∅) := by
  rw [connected_pair]
  change ¬ False
  exact id

theorem add_edge4_lower_control :
    4 ≤ distance (⊥ : SimpleGraph (Fin 4)) (SimpleGraph.edge 0 1) := by
  have hn : ¬ (⊥ : SimpleGraph (Fin 4)).Reachable 0 1 := by
    rw [SimpleGraph.reachable_bot]
    decide
  have ha : (SimpleGraph.edge (0 : Fin 4) 1).Adj 0 1 := by
    rw [SimpleGraph.edge_adj]
    decide
  simpa using (cross_add_lower (u := (0 : Fin 4)) (v := 1) (by decide) hn ha)

end Q810

#print axioms Q810.connected_mono
#print axioms Q810.connected_lift
#print axioms Q810.adjacent_connected
#print axioms Q810.connected_iff_adj_of_two
#print axioms Q810.connected_pair
#print axioms Q810.distance_mono_middle
#print axioms Q810.distance_pos_of_ne
#print axioms Q810.deletion_lower
#print axioms Q810.cross_add_lower
#print axioms Q810.pair_top_control
#print axioms Q810.pair_bot_control
#print axioms Q810.add_edge4_lower_control
