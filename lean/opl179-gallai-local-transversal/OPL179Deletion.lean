import OPL179WalkBridge

namespace OPL179
variable {V : Type*} (G : SimpleGraph V)

theorem longest_induce {s : Set V} {a b : V} (p : G.Walk a b)
    (hp : LongestWalk G p) (h : ∀ x ∈ p.support, x ∈ s) :
    LongestWalk (G.induce s) (p.induce s h) := by
  let f : G.induce s →g G := (SimpleGraph.Embedding.induce (G := G) s).toHom
  have hf : Function.Injective f := (SimpleGraph.Embedding.induce (G := G) s).injective
  have he : (p.induce s h).map f = p := SimpleGraph.Walk.map_induce p h
  have hpath : ((p.induce s h).map f).IsPath := by rw [he]; exact hp.1
  have hlen : (p.induce s h).length = p.length := by
    rw [← SimpleGraph.Walk.length_map f (p.induce s h),he]
    rfl
  refine ⟨hpath.of_map,?_⟩
  intro x y q hq
  have hq' : (q.map f).IsPath := hq.map hf
  have hle := hp.2 _ _ (q.map f) hq'
  rw [SimpleGraph.Walk.length_map] at hle
  rw [hlen]
  exact hle

def WalkTransversal (T : Finset V) : Prop :=
  ∀ (a b : V) (p : G.Walk a b), LongestWalk G p → ∃ x ∈ T, x ∈ p.support

/-- Deleting a finite cover of the edges within the closed anti-neighborhood
    yields a transversal with at most one additional vertex, provided u and
    at least one neighbor remain. C may also contain other vertices. -/
theorem deletion_transversal (u : V) (C : Finset V)
    (hu : u ∉ C) (hne : ∃ v, G.Adj u v ∧ v ∉ C)
    (hc : ∀ x y, ¬G.Adj u x → ¬G.Adj u y → G.Adj x y → x ∈ C ∨ y ∈ C) :
    ∃ T : Finset V, T.card ≤ C.card + 1 ∧ WalkTransversal G T := by
  classical
  let s : Set V := (↑C : Set V)ᶜ
  let u' : ↥s := ⟨u,by change u ∉ C; exact hu⟩
  have hne' : ∃ v : ↥s, (G.induce s).Adj u' v := by
    obtain ⟨v,hv,hvC⟩ := hne
    exact ⟨⟨v,by change v ∉ C; exact hvC⟩,hv⟩
  have hanti : CoSimplicial (G.induce s) u' := by
    intro x y hx hy hxy
    have hx' : ¬G.Adj u x.val := hx
    have hy' : ¬G.Adj u y.val := hy
    have hxy' : G.Adj x.val y.val := hxy
    have hxC : x.val ∉ C := by exact x.property
    have hyC : y.val ∉ C := by exact y.property
    rcases hc x.val y.val hx' hy' hxy' with h|h
    · exact hxC h
    · exact hyC h
  obtain ⟨w,hw⟩ := coSimplicial_gallai (G.induce s) u' hne' hanti
  have hwWalk := (walkGallai_iff (G.induce s) w).mpr hw
  refine ⟨insert w.val C,Finset.card_insert_le _ _,?_⟩
  intro a b p hp
  by_cases hhit : ∃ x, x ∈ C ∧ x ∈ p.support
  · obtain ⟨x,hx,hxp⟩ := hhit
    exact ⟨x,by simp [hx],hxp⟩
  · have havoid : ∀ x ∈ p.support, x ∈ s := by
      intro x hx
      change x ∉ C
      intro hxC
      exact hhit ⟨x,hxC,hx⟩
    have hz : w ∈ (p.induce s havoid).support :=
      hwWalk _ _ _ (longest_induce G p hp havoid)
    let f : G.induce s →g G := (SimpleGraph.Embedding.induce (G := G) s).toHom
    have hm : w.val ∈ ((p.induce s havoid).map f).support := by
      rw [SimpleGraph.Walk.support_map]
      exact List.mem_map.mpr ⟨w,hz,rfl⟩
    have he : (p.induce s havoid).map f = p := SimpleGraph.Walk.map_induce p havoid
    rw [he] at hm
    exact ⟨w.val,by simp,hm⟩

/-- The vertex cover is confined to the non-neighbors and does not remove u;
    consequently every original neighbor is retained. -/
theorem antiNeighborhood_cover_transversal (u : V) (C : Finset V)
    (hu : u ∉ C) (hne : ∃ v, G.Adj u v)
    (hinside : ∀ x ∈ C, ¬G.Adj u x)
    (hc : ∀ x y, ¬G.Adj u x → ¬G.Adj u y → G.Adj x y → x ∈ C ∨ y ∈ C) :
    ∃ T : Finset V, T.card ≤ C.card + 1 ∧ WalkTransversal G T := by
  obtain ⟨v,hv⟩ := hne
  exact deletion_transversal G u C hu ⟨v,hv,fun hvC => (hinside v hvC) hv⟩ hc

end OPL179
