import LovaszAudit
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace LovaszMin
open Classical
noncomputable section
universe u

/-- Mathlib's actual matching subtype on precisely the retained
vertices of the original graph, not an alternate graph language. -/
theorem nativePerfect_iff_subgraphMatching {V : Type u} (G : SimpleGraph V)
    (Z : Finset V) :
    NativePerfect G Z ↔
      ∃ M : G.Subgraph, M.verts = (↑Z : Set V)ᶜ ∧ M.IsMatching := by
  constructor
  · rintro ⟨R,hR⟩
    let M : G.Subgraph := {
      verts := (↑Z : Set V)ᶜ
      Adj := R
      adj_sub := fun h => (hR.2.1 _ _ h).2.2
      edge_vert := fun h => (hR.2.1 _ _ h).1
      symm := ⟨hR.1⟩ }
    refine ⟨M,rfl,?_⟩
    intro v hv
    exact hR.2.2 v hv
  · rintro ⟨M,hverts,hm⟩
    refine ⟨M.Adj,?_,?_,?_⟩
    · exact M.symm.symm
    · intro a b h
      refine ⟨?_,?_,M.adj_sub h⟩
      · have hm' := M.edge_vert h
        rw [hverts] at hm'
        exact hm'
      · have hm' := M.edge_vert (M.symm.symm a b h)
        rw [hverts] at hm'
        exact hm'
    · intro a h
      apply hm
      rw [hverts]
      exact h

/-- Exact original numerical bound, entirely expressed in the
upstream graph and matching types. No assumptions that the three
deletion sets are distinct or nonempty. -/
theorem matching_smaller_count {V : Type u} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 3 → Finset V)
    (hn : Fintype.card V < 7) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 1 := by
  apply native_small_count G Z hZ hn
  · intro i
    exact (nativePerfect_iff_subgraphMatching G (Z i)).mpr (ha i)
  · intro a b h
    obtain ⟨i,hi⟩ := hm a b h
    exact ⟨i,fun h => hi ((nativePerfect_iff_subgraphMatching _ _).mp h)⟩

theorem matching_seven_count :
    ∃ (G : SimpleGraph (Fin 7)) (Z : Fin 3 → Finset (Fin 7)),
      (∀ i, (Z i).card ≤ 1) ∧
      (∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set (Fin 7))ᶜ ∧ M.IsMatching) ∧
      (∀ a b, G.Adj a b → ∃ i,
        ¬ ∃ M : (nativeRemove G a b).Subgraph,
          M.verts = (↑(Z i) : Set (Fin 7))ᶜ ∧ M.IsMatching) ∧
      ¬NativeBipartite G ∧
      1 < (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card := by
  obtain ⟨G,Z,hZ,ha,hm,hb,hv⟩ := native_seven_count
  refine ⟨G,Z,hZ,?_,?_,hb,hv⟩
  · intro i
    exact (nativePerfect_iff_subgraphMatching G (Z i)).mp (ha i)
  · intro a b h
    obtain ⟨i,hi⟩ := hm a b h
    exact ⟨i,fun h => hi ((nativePerfect_iff_subgraphMatching _ _).mpr h)⟩

#check matching_smaller_count
#check matching_seven_count
#print axioms nativePerfect_iff_subgraphMatching
#print axioms matching_smaller_count
#print axioms matching_seven_count
end
end LovaszMin
