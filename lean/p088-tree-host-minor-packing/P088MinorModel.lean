import P088TreeMetric

namespace P088
open SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)

/-- Literal branch-set model from Kaul §1: nonempty connected, pairwise disjoint,
    and adjacent for every pattern edge. Nonedges are not constrained. -/
def IsMinorModel (B : W → Finset V) : Prop :=
  (∀ i, WalkConnected G (↑(B i) : Set V)) ∧
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)

def Model := {B : W → Finset V // IsMinorModel G H B}

def ModelSupport (B : W → Finset V) : Set V :=
  {v | ∃ i, v ∈ B i}

/-- The custom branch-local walk predicate is exactly native induced connectedness. -/
theorem walk_connected_native {S : Set V} (h : WalkConnected G S) : (G.induce S).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    obtain ⟨p,hp⟩ := h.2 x.val x.property y.val y.property
    exact ⟨p.induce S hp⟩
  · obtain ⟨x,hx⟩ := h.1
    exact ⟨⟨x,hx⟩⟩

theorem minor_model_native_iff (B : W → Finset V) :
    IsMinorModel G H B ↔
      (∀ i, (G.induce (↑(B i) : Set V)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨fun i => walk_connected_native G (h1 i),h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨fun i => native_connected_walk _ (h1 i),h2,h3⟩

/-- Lift pattern walks to host walks through successive connected branches,
    using actual edges between neighboring branches. -/
theorem model_walk (B : W → Finset V) (hB : IsMinorModel G H B)
    {i j : W} (p : H.Walk i j) :
    ∀ x ∈ B i, ∀ y ∈ B j,
      ∃ q : G.Walk x y, ∀ v ∈ q.support, v ∈ ModelSupport B := by
  induction p with
  | nil =>
    intro x hx y hy
    obtain ⟨q,hq⟩ := (hB.1 _).2 x hx y hy
    exact ⟨q,fun v hv => ⟨_,hq v hv⟩⟩
  | @cons i d j h p ih =>
    intro x hx y hy
    obtain ⟨a,ha,b,hb,hab⟩ := hB.2.2 i d h
    obtain ⟨l,hl⟩ := (hB.1 i).2 x hx a ha
    obtain ⟨q,hq⟩ := ih b hb y hy
    refine ⟨l.append (.cons hab q),?_⟩
    intro v hv
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with hv | rfl | hv
    · exact ⟨i,hl v hv⟩
    · exact ⟨i,ha⟩
    · exact hq v hv

/-- For a connected pattern (in particular a tree), union of all model
    branches is a connected region in the host. -/
theorem model_support_connected (B : W → Finset V) (hB : IsMinorModel G H B)
    (hH : H.Connected) : WalkConnected G (ModelSupport B) := by
  obtain ⟨v⟩ := hH.nonempty
  obtain ⟨x,hx⟩ := (hB.1 v).1
  refine ⟨⟨x,⟨v,hx⟩⟩,?_⟩
  intro a ha b hb
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨p⟩ := hH i j
  exact model_walk G H B hB p a hi b hj

/-- Lift an actual induced-subgraph minor model to the original host. -/
theorem lift_model (D : Set V) (B : W → Finset D)
    (hB : IsMinorModel (G.induce D) H B) :
    IsMinorModel G H (fun i => (B i).image Subtype.val) := by
  classical
  let f : G.induce D →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨x,hx⟩ := (hB.1 i).1
    refine ⟨⟨x.val,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩,?_⟩
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨p,hp⟩ := (hB.1 i).2 a ha b hb
    refine ⟨p.map f,?_⟩
    intro v hv
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hv
    exact Finset.mem_image.mpr ⟨w,hp w hw,he⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,hxe⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp hw
    have he : x = y := Subtype.ext (hxe.trans hye.symm)
    exact Finset.disjoint_left.mp (hB.2.1 i j hij) hx (he.symm ▸ hy)
  · intro i j hij
    obtain ⟨x,hx,y,hy,hxy⟩ := hB.2.2 i j hij
    exact ⟨x.val,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      y.val,Finset.mem_image.mpr ⟨y,hy,rfl⟩,hxy⟩

end P088
