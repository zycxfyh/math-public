import FCLovaszMultipartiteUpper
import FCLovaszMultipartiteEight
open FCLovaszMultipartite

example (x y : Fin 7) : ∃ P : (partGraph (fun v : Fin 7 => v)).Walk x y,
    P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected ((partGraph (fun v : Fin 7 => v)).induce {v | v ∉ P.support}) 3 := by
  apply multipartite_lovasz_upper (fun v : Fin 7 => v) 3
  apply (exact_multipartite_connected _ _).mpr
  refine ⟨by decide, ?_⟩
  unfold outside
  decide +kernel

example (x y : Fin 6) : ∃ P : graph6.Walk x y,
    P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected (graph6.induce {v | v ∉ P.support}) 1 :=
  multipartite_lovasz_upper label6 1 graph6_four_connected x y

#print axioms short_induced_path
#print axioms multipartite_lovasz_upper
#print axioms isKConnected_induce_congr
#print axioms graph6_cut_obstruction
#print axioms graph8_cut_obstruction
