import LovaszDenseU1AllRows
namespace LovaszMin.DenseColour
open Classical FourSmallGeneral FourGenericRootReduction FourGenericHierarchy
noncomputable section

/-- The exact order-13 extremal upper bound in the original semantics,
without requiring distinct roots, any non-bipartite or connectedness
premise, or an external search oracle. -/
theorem labeled_high_at_most_five13 (g:Graph 13) (ds:Fin 4→Option (Fin 13))
    (ha:AdmissibleT g ds) (hm:MinimalT g ds): (High g).card≤5 := by
  by_contra! h
  obtain ⟨q,H⟩:=exists_coloured g ds ha hm (by omega)
  exact no_coloured_of_certificates all_rows H

theorem native_high_at_most_five13 {V:Type*}[Fintype V] (G:SimpleGraph V) (Z:Fin 4→Finset V)
    (hn:Fintype.card V=13) (hZ:∀ i,(Z i).card≤1)
    (ha:∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching)
    (hm:∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set V)ᶜ∧M.IsMatching):
    (Finset.univ.filter fun v=>3≤G.degree v).card≤5 :=
  native_bound_of_labeled labeled_high_at_most_five13 G Z hn hZ ha hm

/-- Exactly five high-degree vertices are attained at order 13 on a
non-bipartite original counterexample. The old original witness is
consumed once; no prior witness is regenerated. -/
theorem exact_five_attained :
    ∃ (G:SimpleGraph (Fin 13)) (Z:Fin 4→Finset (Fin 13)),
      (∀ i,(Z i).card≤1) ∧
      (∀ i,∃ M:G.Subgraph,M.verts=(↑(Z i):Set (Fin 13))ᶜ∧M.IsMatching) ∧
      (∀ a b,G.Adj a b→∃ i,¬∃ M:(nativeRemove G a b).Subgraph,
        M.verts=(↑(Z i):Set (Fin 13))ᶜ∧M.IsMatching) ∧
      ¬NativeBipartite G ∧
      (Finset.univ.filter fun v=>3≤G.degree v).card=5 := by
  obtain ⟨G,Z,hZ,ha,hm,hnb,hh⟩:=FourQualification.original_t4_exists_thirteen
  have hb:=native_high_at_most_five13 G Z (by simp) hZ ha hm
  exact ⟨G,Z,hZ,ha,hm,hnb,by omega⟩

#print axioms labeled_high_at_most_five13
#print axioms native_high_at_most_five13
#print axioms exact_five_attained
end
end LovaszMin.DenseColour
