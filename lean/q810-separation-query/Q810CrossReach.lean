import Q810CrossBase

namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem side_miss_of_all_extra (G : SimpleGraph V) (A : Finset V) (hc : CrossComplete G A)
    (u v : V) (hu : u ∈ A) (hv : v ∉ A) (q : Query V)
    (hut : u ∈ q.kept) (hvt : v ∈ q.kept)
    (hUV : ¬ ((G \ SimpleGraph.edge u v).induce (q.kept : Set V)).Reachable
      ⟨u,hut⟩ ⟨v,hvt⟩)
    (hn : ¬ connected (G \ SimpleGraph.edge u v) q)
    (hs : ∀ w ∈ q.kept, w ≠ u → w ≠ v → w ∈ A) :
    SideMiss G A u v q := by
  classical
  let I := (G \ SimpleGraph.edge u v).induce (q.kept : Set V)
  let U : (q.kept : Set V) := ⟨u,hut⟩
  let W : (q.kept : Set V) := ⟨v,hvt⟩
  have reachW (z : (q.kept : Set V)) (hzu : z.val ≠ u) : I.Reachable z W := by
    by_cases hzv : z.val = v
    · have he : z = W := Subtype.ext hzv
      rw [he] <;> exact SimpleGraph.Reachable.rfl
    · have ha : I.Adj z W := adj_after_left
        (hc z.val v (hs z.val z.property hzu hzv) hv) hzu hzv
      exact ha.reachable
  have hpair : q.left = u ∨ q.right = u := by
    by_contra h
    exact hn ((reachW ⟨q.left,q.left_mem⟩ (fun e => h (Or.inl e))).trans
      (reachW ⟨q.right,q.right_mem⟩ (fun e => h (Or.inr e))).symm)
  refine ⟨hut,hvt,hpair,?_⟩
  intro w ht hwu hwv
  refine ⟨hs w ht hwu hwv,?_⟩
  intro ha
  let z : (q.kept : Set V) := ⟨w,ht⟩
  have hadj : I.Adj U z := (adj_after_left ha.symm hwu hwv).symm
  exact hUV (hadj.reachable.trans (reachW z hwu))

theorem side_miss_not_connected (G : SimpleGraph V) (A : Finset V)
    (u v : V) (huv : u ≠ v) (q : Query V) (h : SideMiss G A u v q) :
    ¬ connected (G \ SimpleGraph.edge u v) q := by
  classical
  obtain ⟨hut,hvt,hpair,hex⟩ := h
  let I := (G \ SimpleGraph.edge u v).induce (q.kept : Set V)
  let U : (q.kept : Set V) := ⟨u,hut⟩
  have noAdj (z : (q.kept : Set V)) : ¬ I.Adj U z := by
    intro hz
    have ha : (G \ SimpleGraph.edge u v).Adj u z.val := hz
    have hh := (SimpleGraph.sdiff_adj _ _ _ _).mp ha
    by_cases hzu : z.val = u
    · exact hh.1.ne hzu.symm
    by_cases hzv : z.val = v
    · exact hh.2 ((SimpleGraph.edge_adj _ _ _ _).mpr
        ⟨Or.inl ⟨rfl,hzv⟩,fun he => huv (he.trans hzv)⟩)
    · exact (hex z.val z.property hzu hzv).2 hh.1
  have isolated (z : (q.kept : Set V)) (hz : z ≠ U) : ¬ I.Reachable U z := by
    intro hr
    obtain ⟨w,hw⟩ := hr.nonempty_neighborSet_left hz.symm
    exact noAdj w hw
  let l : (q.kept : Set V) := ⟨q.left,q.left_mem⟩
  let r : (q.kept : Set V) := ⟨q.right,q.right_mem⟩
  intro hreach
  have hreach' : I.Reachable l r := hreach
  rcases hpair with hl | hr
  · have he : l = U := Subtype.ext hl
    have hne : r ≠ U := by
      intro e
      exact q.ordered.ne (hl.trans (congrArg Subtype.val e).symm)
    exact isolated r hne (he ▸ hreach')
  · have he : r = U := Subtype.ext hr
    have hne : l ≠ U := by
      intro e
      exact q.ordered.ne ((congrArg Subtype.val e).trans hr.symm)
    exact isolated l hne (he ▸ hreach'.symm)

end Q810
