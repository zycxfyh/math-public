import LovaszBipartiteUpper

namespace LovaszMin.BipartiteParity
open Classical BipartiteStructure BipartiteUpper
noncomputable section

theorem retained_even {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Finset V)
    (h : ∃ M : G.Subgraph, M.verts = (↑Z : Set V)ᶜ ∧ M.IsMatching) :
    Even (Fintype.card V - Z.card) := by
  obtain ⟨M,hm,hmatch⟩ := h
  have hh := hmatch.even_card
  have hEq : M.verts.toFinset = Zᶜ := by
    ext v
    simp [hm]
  rwa [hEq,Finset.card_compl] at hh

theorem small_test_parity {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Finset V)
    (hZ : Z.card ≤ 1)
    (h : ∃ M : G.Subgraph, M.verts = (↑Z : Set V)ᶜ ∧ M.IsMatching) :
    Z.card = Fintype.card V % 2 := by
  have he := Nat.even_iff.mp (retained_even G Z h)
  have hn := Finset.card_le_univ Z
  omega

/-- If every deletion is empty, edge-minimality makes the whole graph a
matching (with all vertices covered). This does not even need bipartiteness. -/
theorem empty_tests_degree_one {V I : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : I → Finset V) (i0 : I)
    (hZ : ∀ i, Z i = ∅) (ha : ∀ i, NativePerfect G (Z i))
    (hm : ∀ a b, G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove G a b) (Z i)) :
    ∀ v, G.degree v = 1 := by
  have ha0 : NativePerfect G ∅ := by simpa [hZ i0] using ha i0
  obtain ⟨H,hle,hd,hu⟩ := (nativePerfect_iff_matchingGraph G ∅).mp ha0
  have hperf : NativePerfect H ∅ := ⟨H.Adj,(fun _ _ he=>he.symm),
    (fun a b h => ⟨(hd a b h).1,(hd a b h).2,h⟩),hu⟩
  have hEq := minimal_spanning_eq Z hm hle (fun i=>by simpa [hZ i] using hperf)
  intro v
  rw [hEq]
  apply (H.degree_eq_one_iff_existsUnique_adj (v := v)).mpr
  exact hu v (by simp)

/-- All original r=1 tests, arbitrary repetition and nonempty test index
family, including the even-order case. X is the actual union. -/
theorem bipartite_r1_high_bound {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (Z : I → Finset V) (i0 : I) (hb : NativeBipartite G)
    (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i, ¬∃ M : (nativeRemove G a b).Subgraph,
      M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤
      min ((Finset.univ.biUnion Z).card-2) ((Fintype.card V-3)/4) := by
  classical
  have hcards (i : I) := small_test_parity G (Z i) (hZ i) (ha i)
  by_cases he : Fintype.card V % 2 = 0
  · have hz (i : I) : Z i = ∅ := Finset.card_eq_zero.mp ((hcards i).trans he)
    have ha' (i : I) := (nativePerfect_iff_subgraphMatching _ _).mpr (ha i)
    have hm' : ∀ a b, G.Adj a b → ∃ i, ¬NativePerfect (nativeRemove G a b) (Z i) := by
      intro a b h
      obtain ⟨i,hi⟩ := hm a b h
      exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mp hp)⟩
    have hdeg := empty_tests_degree_one G Z i0 hz ha' hm'
    simp [hdeg]
  · have h1 : Fintype.card V % 2 = 1 := by omega
    have hz (i : I) : ∃ v, Z i = {v} := Finset.card_eq_one.mp ((hcards i).trans h1)
    let roots (i : I) := Classical.choose (hz i)
    have hroot (i : I) : Z i = {roots i} := Classical.choose_spec (hz i)
    have ha' (i : I) : ∃ M : G.Subgraph, M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching :=
      hroot i ▸ ha i
    have hm' : ∀ a b, G.Adj a b → ∃ i, ¬∃ M : (nativeRemove G a b).Subgraph,
      M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching := by
      intro a b h
      obtain ⟨i,hi⟩ := hm a b h
      exact ⟨i,hroot i ▸ hi⟩
    have hh := singleton_bipartite_high_bound G roots i0 hb ha' hm'
    have hEq : Finset.univ.biUnion Z = Finset.univ.image roots := by
      ext v
      simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]
      simp [hroot,eq_comm]
    rwa [hEq]

#print axioms retained_even
#print axioms empty_tests_degree_one
#print axioms bipartite_r1_high_bound
end
end LovaszMin.BipartiteParity
