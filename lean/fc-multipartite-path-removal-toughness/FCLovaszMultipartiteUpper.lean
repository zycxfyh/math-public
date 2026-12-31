/- Uncompiled follow-on. Literal induced short path, separate dependency root.
   No claim about arbitrary (non-multipartite) Lovász graphs. -/
import FCLovaszMultipartiteSix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace FCLovaszMultipartite
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem short_induced_path (c : V → I) (k : ℕ)
    (h : IsKConnected (partGraph c) (k+3)) (x y : V) :
    ∃ P : (partGraph c).Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      P.support.toFinset.card ≤ 3 := by
  by_cases hxy : x=y
  · subst y
    let P : (partGraph c).Walk x x := .nil
    refine ⟨P, Walk.IsPath.nil, ?_, by simp [P]⟩
    intro a ha b hb hab
    rw [Walk.mem_verts_toSubgraph] at ha hb
    have ea : a=x := by simpa [P] using ha
    have eb : b=x := by simpa [P] using hb
    exact False.elim (hab (congrArg c (ea.trans eb.symm)))
  · by_cases hc : c x≠c y
    · have h1 : (partGraph c).Adj x y := hc
      let P : (partGraph c).Walk x y := .cons h1 .nil
      refine ⟨P, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def]
        simp [P,hxy]
      · intro a ha b hb hab
        rw [Walk.mem_verts_toSubgraph] at ha hb
        have ea : a=x ∨ a=y := by simpa [P] using ha
        have eb : b=x ∨ b=y := by simpa [P] using hb
        have edge : P.toSubgraph.Adj x y := by
          change (Walk.cons h1 Walk.nil).toSubgraph.Adj x y
          rw [Walk.toSubgraph_cons_nil_eq_subgraphOfAdj]
          exact rfl
        rcases ea with rfl|rfl <;> rcases eb with rfl|rfl
        · exact False.elim (hab rfl)
        · exact edge
        · exact edge.symm
        · exact False.elim (hab rfl)
      · simp [P,hxy]
    · have he : c x=c y := not_ne_iff.mp hc
      have hout := (exact_multipartite_connected c (k+3)).mp h
      obtain ⟨z,_,hz⟩ := exists_outside_rem c (c x) (∅ : Finset V)
        (by change 0 < (outside c (c x)).card; have := hout.2 (c x); omega)
      have h1 : (partGraph c).Adj x z := hz.symm
      have h2 : (partGraph c).Adj z y := fun eq => hz (eq.trans he.symm)
      let P : (partGraph c).Walk x y := .cons h1 (.cons h2 .nil)
      have hzx : x≠z := h1.ne
      have hzy : z≠y := h2.ne
      refine ⟨P, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def]
        simp [P,hzx,hzy,hxy]
      · intro a ha b hb hab
        rw [Walk.mem_verts_toSubgraph] at ha hb
        have ea : a=x ∨ a=z ∨ a=y := by simpa [P] using ha
        have eb : b=x ∨ b=z ∨ b=y := by simpa [P] using hb
        have edge1 : P.toSubgraph.Adj x z := by
          change (Walk.cons h1 (Walk.cons h2 Walk.nil)).toSubgraph.Adj x z
          rw [Walk.toSubgraph,Subgraph.sup_adj]
          exact Or.inl rfl
        have edge2 : P.toSubgraph.Adj z y := by
          change (Walk.cons h1 (Walk.cons h2 Walk.nil)).toSubgraph.Adj z y
          rw [Walk.toSubgraph,Subgraph.sup_adj,Walk.toSubgraph_cons_nil_eq_subgraphOfAdj]
          exact Or.inr rfl
        rcases ea with rfl|rfl|rfl <;> rcases eb with rfl|rfl|rfl
        · exact False.elim (hab rfl)
        · exact edge1
        · exact False.elim (hab he)
        · exact edge1.symm
        · exact False.elim (hab rfl)
        · exact edge2
        · exact False.elim (hab he.symm)
        · exact edge2.symm
        · exact False.elim (hab rfl)
      · simp [P,hzx,hzy,hxy]

theorem multipartite_lovasz_upper (c : V → I) (k : ℕ)
    (h : IsKConnected (partGraph c) (k+3)) (x y : V) :
    ∃ P : (partGraph c).Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected ((partGraph c).induce {v | v ∉ P.support}) k := by
  obtain ⟨P,hP,hi,hcard⟩ := short_induced_path c k h x y
  have hcond := (exact_multipartite_connected c (k+3)).mp h
  have hdel := deletion_upper c P.support.toFinset k 3 hcard hcond.1 hcond.2
  have he : ((P.support.toFinset : Set V)ᶜ) = {v | v ∉ P.support} := by
    ext v
    simp
  exact ⟨P,hP,hi,(isKConnected_induce_congr (partGraph c) k _ _ he).mp hdel⟩

end FCLovaszMultipartite
