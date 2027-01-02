import Q810UnionTransport
import Q810Endpoint
import Q810CrossCount

/-! The one-edge toggle on the original labelled native SimpleGraph. -/
namespace Q810
open SimpleGraph
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]

noncomputable def edgeToggle (G : SimpleGraph V) (u v : V) : SimpleGraph V := by
  classical
  exact if G.Adj u v then G \ SimpleGraph.edge u v else G ⊔ SimpleGraph.edge u v

theorem toggle_adj (G : SimpleGraph V) (u v : V) (hne : u ≠ v) :
    (edgeToggle G u v).Adj u v ↔ ¬ G.Adj u v := by
  classical
  have he : (SimpleGraph.edge u v).Adj u v :=
    (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩
  by_cases ha : G.Adj u v
  · simp [edgeToggle,ha,SimpleGraph.sdiff_adj,he]
  · simp [edgeToggle,ha,SimpleGraph.sup_adj,he]

theorem toggle_ne (G : SimpleGraph V) (u v : V) (hne : u ≠ v) :
    edgeToggle G u v ≠ G := by
  intro h
  have hh := toggle_adj G u v hne
  rw [h] at hh
  by_cases ha : G.Adj u v
  · exact hh.mp ha ha
  · exact ha (hh.mpr ha)

theorem toggle_other (G : SimpleGraph V) (u v x y : V)
    (hn : ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))) :
    (edgeToggle G u v).Adj x y ↔ G.Adj x y := by
  classical
  have he : ¬ (SimpleGraph.edge u v).Adj x y :=
    fun h => hn ((SimpleGraph.edge_adj _ _ _ _).mp h).1
  by_cases ha : G.Adj u v <;>
    simp [edgeToggle,ha,SimpleGraph.sdiff_adj,SimpleGraph.sup_adj,he]

theorem toggle_induce (G : SimpleGraph V) (A : Finset V) (u v : Part A) :
    (edgeToggle G u.val v.val).induce (A : Set V) =
      edgeToggle (G.induce (A : Set V)) u v := by
  classical
  have eh (x y : Part A) :
      (SimpleGraph.edge u.val v.val).Adj x.val y.val ↔
        (SimpleGraph.edge u v).Adj x y := by
    rw [SimpleGraph.edge_adj,SimpleGraph.edge_adj]
    simp only [Subtype.ext_iff]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨h, fun e => hn (congrArg Subtype.val e)⟩
    · rintro ⟨h,hn⟩
      exact ⟨h, fun e => hn (Subtype.ext e)⟩
  have hcase : (G.induce (A : Set V)).Adj u v ↔ G.Adj u.val v.val := Iff.rfl
  by_cases ha : G.Adj u.val v.val
  · have hc := hcase.mpr ha
    simp only [edgeToggle,if_pos ha,if_pos hc]
    ext x y
    change (G \ SimpleGraph.edge u.val v.val).Adj x.val y.val ↔
      ((G.induce (A : Set V)) \ SimpleGraph.edge u v).Adj x y
    rw [SimpleGraph.sdiff_adj,SimpleGraph.sdiff_adj,eh] <;> rfl
  · have hc : ¬ (G.induce (A : Set V)).Adj u v := fun h => ha (hcase.mp h)
    simp only [edgeToggle,if_neg ha,if_neg hc]
    ext x y
    change (G ⊔ SimpleGraph.edge u.val v.val).Adj x.val y.val ↔
      ((G.induce (A : Set V)) ⊔ SimpleGraph.edge u v).Adj x y
    rw [SimpleGraph.sup_adj,SimpleGraph.sup_adj,eh] <;> rfl

theorem toggle_outside (G : SimpleGraph V) (A : Finset V) (u v : Part A)
    (x y : V) (hy : y ∉ A) :
    (edgeToggle G u.val v.val).Adj x y ↔ G.Adj x y := by
  apply toggle_other
  rintro (⟨_,hy'⟩ | ⟨_,hy'⟩)
  · exact hy (hy'.symm ▸ v.property)
  · exact hy (hy'.symm ▸ u.property)

theorem toggle_crossComplete (G : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A) (u v : Part A) :
    CrossComplete (edgeToggle G u.val v.val) A :=
  fun x y hx hy => (toggle_outside G A u v x y hy).mpr (hG x y hx hy)

theorem toggle_noCross (G : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (u v : Part A) :
    NoCross (edgeToggle G u.val v.val) A :=
  fun x y hx hy ha => hG x y hx hy ((toggle_outside G A u v x y hy).mp ha)

theorem toggle_complement (G : SimpleGraph V) (A : Finset V) (u v : Part A) :
    (edgeToggle G u.val v.val).induce (opposite A : Set V) =
      G.induce (opposite A : Set V) := by
  ext x y
  exact toggle_outside G A u v x.val y.val ((mem_opposite A y.val).mp y.property)

theorem toggle_join_distance (G : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A) (u v : Part A) :
    distance G (edgeToggle G u.val v.val) =
      distance (G.induce (A : Set V)) (edgeToggle (G.induce (A : Set V)) u v) := by
  rw [join_internal_exact G _ A hG (toggle_crossComplete G A hG u v)
    (fun x y _ hy => (toggle_outside G A u v x y hy).symm),toggle_induce]

theorem toggle_union_distance (G : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (u v : Part A) :
    distance G (edgeToggle G u.val v.val) =
      distance (G.induce (A : Set V)) (edgeToggle (G.induce (A : Set V)) u v) *
        2 ^ (opposite A).card := by
  rw [union_distance_exact G _ A hG (toggle_noCross G A hG u v),
    toggle_induce,toggle_complement]
  have hz : mismatches (G.induce (opposite A : Set V)) (G.induce (opposite A : Set V)) = ∅ := by
    ext q
    simp
  simp [distance,hz]

theorem dominance_distance_symm (G H : SimpleGraph V) : distance G H = distance H G := by
  classical
  have he : mismatches G H = mismatches H G := by
    ext q
    rw [mem_mismatches,mem_mismatches]
    exact ⟨fun h e => h e.symm,fun h e => h e.symm⟩
  unfold distance
  rw [he]

end Q810
