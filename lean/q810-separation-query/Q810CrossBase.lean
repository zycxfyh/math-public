import Q810JoinInternal

/-! A deleted join edge, with exact endpoint/shore guards. -/
namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

def opposite (A : Finset V) : Finset V := Finset.univ \ A

@[simp] theorem mem_opposite (A : Finset V) (x : V) :
    x ∈ opposite A ↔ x ∉ A := by simp [opposite]

theorem cross_opposite (G : SimpleGraph V) (A : Finset V)
    (h : CrossComplete G A) : CrossComplete G (opposite A) := by
  intro u v hu hv
  have hu' : u ∉ A := (mem_opposite A u).mp hu
  have hv' : v ∈ A := by
    by_contra hn
    exact hv ((mem_opposite A v).mpr hn)
  exact (h v u hv' hu').symm

def SideMiss (G : SimpleGraph V) (A : Finset V) (u v : V) (q : Query V) : Prop :=
  u ∈ q.kept ∧ v ∈ q.kept ∧ (q.left = u ∨ q.right = u) ∧
  ∀ w ∈ q.kept, w ≠ u → w ≠ v → w ∈ A ∧ ¬ G.Adj u w

theorem adj_after_other {G : SimpleGraph V} {u v x y : V}
    (h : G.Adj x y) (hn : ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))) :
    (G \ SimpleGraph.edge u v).Adj x y := by
  apply (SimpleGraph.sdiff_adj _ _ _ _).mpr
  exact ⟨h, fun he => hn ((SimpleGraph.edge_adj _ _ _ _).mp he).1⟩

theorem adj_after_left {G : SimpleGraph V} {u v x y : V}
    (h : G.Adj x y) (hxu : x ≠ u) (hxv : x ≠ v) :
    (G \ SimpleGraph.edge u v).Adj x y := by
  apply adj_after_other h
  rintro (⟨he,_⟩ | ⟨he,_⟩)
  · exact hxu he
  · exact hxv he

theorem induced_delete_eq_absent (G : SimpleGraph V) (u v : V) (q : Query V)
    (h : u ∉ q.kept ∨ v ∉ q.kept) :
    G.induce (q.kept : Set V) = (G \ SimpleGraph.edge u v).induce (q.kept : Set V) := by
  ext x y
  change G.Adj x.val y.val ↔ (G \ SimpleGraph.edge u v).Adj x.val y.val
  constructor
  · intro ha
    apply adj_after_other ha
    rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact h.elim (fun hu => hu (hx ▸ x.property)) (fun hv => hv (hy ▸ y.property))
    · exact h.elim (fun hu => hu (hy ▸ y.property)) (fun hv => hv (hx ▸ x.property))
  · intro ha
    exact ((SimpleGraph.sdiff_adj _ _ _ _).mp ha).1

theorem mismatch_retains_deleted (G : SimpleGraph V) (u v : V) (q : Query V)
    (h : q ∈ mismatches G (G \ SimpleGraph.edge u v)) :
    u ∈ q.kept ∧ v ∈ q.kept := by
  have hn := (mem_mismatches _ _ q).mp h
  constructor
  · by_contra hu
    apply hn
    unfold connected
    rw [induced_delete_eq_absent G u v q (Or.inl hu)]
  · by_contra hv
    apply hn
    unfold connected
    rw [induced_delete_eq_absent G u v q (Or.inr hv)]

/-- Each additional retained vertex reaches one pivot along a remaining cross edge. -/
theorem reach_pivot (G : SimpleGraph V) (A : Finset V) (hc : CrossComplete G A)
    (u v : V) (hu : u ∈ A) (hv : v ∉ A) (q : Query V)
    (hut : u ∈ q.kept) (hvt : v ∈ q.kept) (z : (q.kept : Set V)) :
    ((G \ SimpleGraph.edge u v).induce (q.kept : Set V)).Reachable z ⟨u,hut⟩ ∨
    ((G \ SimpleGraph.edge u v).induce (q.kept : Set V)).Reachable z ⟨v,hvt⟩ := by
  classical
  let I := (G \ SimpleGraph.edge u v).induce (q.kept : Set V)
  let U : (q.kept : Set V) := ⟨u,hut⟩
  let W : (q.kept : Set V) := ⟨v,hvt⟩
  change I.Reachable z U ∨ I.Reachable z W
  by_cases hzu : z.val = u
  · left
    have he : z = U := Subtype.ext hzu
    rw [he] <;> exact SimpleGraph.Reachable.rfl
  by_cases hzv : z.val = v
  · right
    have he : z = W := Subtype.ext hzv
    rw [he] <;> exact SimpleGraph.Reachable.rfl
  by_cases za : z.val ∈ A
  · right
    have ha : I.Adj z W := adj_after_left (hc z.val v za hv) hzu hzv
    exact ha.reachable
  · left
    have ha : I.Adj z U := adj_after_left (hc u z.val hu za).symm hzu hzv
    exact ha.reachable

end Q810
