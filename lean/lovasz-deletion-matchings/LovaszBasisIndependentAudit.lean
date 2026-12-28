import LovaszBasisOriginalOrder

namespace LovaszMin.BasisCatalog

#check original_basis_full_catalog
#check original_basis_iff_local
#check original_basis_iff_unique_signature
#check GenStep.preserves
#check generated_not_iso
#check every_signature_realized
#check permutation_shape_iff_key
#check signature_order_counts
#print axioms original_basis_full_catalog
#print axioms original_basis_iff_local
#print axioms GenStep.preserves
#print axioms generated_not_iso
#print axioms signature_order_counts

theorem represented_vertex_count (B : RootedGraph) (s : Signature)
    (h : Represents (decode B.g) B.r s) :
    B.n = signatureOrder s := by
  obtain ⟨e, _⟩ := h
  rcases s with A | c
  · change decode B.g ≃g TriangleGraph A at e
    have hc := Fintype.card_congr e.toEquiv
    rw [triangle_order] at hc
    simpa using hc
  · change decode B.g ≃g SingletonGraph c at e
    have hc := Fintype.card_congr e.toEquiv
    rw [singleton_order] at hc
    simpa using hc

theorem original_basis_order_bound (B : RootedGraph) (h : OriginalBasis B) :
    B.n = 3 ∨ B.n = 5 ∨ B.n = 7 ∨ B.n = 9 := by
  obtain ⟨s,hs,_⟩ := original_basis_catalog_exact B h
  have hc := represented_vertex_count B s hs
  have hk : ∀ s : Signature, signatureOrder s=3 ∨ signatureOrder s=5 ∨
      signatureOrder s=7 ∨ signatureOrder s=9 := by decide
  rw [hc]
  exact hk s

def badGraph : Graph 3 :=
  ⟨fun _ _=>false, by intros; rfl, by intros; rfl⟩

def badRooted : RootedGraph :=
  ⟨3,badGraph,id,fun _ _ h=>h⟩

theorem empty_three_roots_not_basis : ¬ OriginalBasis badRooted := by
  intro h
  obtain ⟨m, hm⟩ := h.1 0
  change Matching badGraph (some (0 : Fin 3)) m at hm
  have hb := (hm.2 (1 : Fin 3) (by decide)).2.2
  simp [badRooted,badGraph] at hb

theorem empty_three_roots_no_catalog :
    ¬ ∃ s, Represents (decode badRooted.g) badRooted.r s := by
  rintro ⟨s,h⟩
  exact empty_three_roots_not_basis (original_basis_of_representation badRooted h)

theorem distinct_families_negative :
    ¬ PermRep (.inl ∅) (.inr none) := by
  intro h
  have he := (permutation_shape_iff_key _ _).mp h
  have hn : permutationKey (.inl ∅) ≠ permutationKey (.inr none) := by decide
  exact hn he

#print axioms represented_vertex_count
#print axioms original_basis_order_bound
#print axioms empty_three_roots_not_basis
#print axioms empty_three_roots_no_catalog
#print axioms distinct_families_negative

end LovaszMin.BasisCatalog
