import OPL362NoCliqueSeparatorAudit
namespace GeodeticClique
open SimpleGraph
theorem fresh_connected_complement {V : Type*} (G : SimpleGraph V)
    (hg : Geodetic G) (hdelete : ∀ p : V, (G.induce ({p} : Set V)ᶜ).Preconnected)
    (S : Set V) (hS : ∀ p q, p ∈ S → q ∈ S → p ≠ q → G.Adj p q)
    (hn : Nonempty ↥(Sᶜ)) : (G.induce Sᶜ).Connected :=
  by exact { preconnected := no_clique_separator_of_delete_vertex_preconnected G hg hdelete S hS, nonempty := hn }

#print axioms no_clique_separator_of_delete_vertex_preconnected
#print axioms fresh_connected_complement
#print axioms pathThree_delete_middle
#print axioms pathThree_delete_middle_not_preconnected
end GeodeticClique
