import P088TreeConnected

namespace P088
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Native graph balls thickening an entire vertex region.
    All metric results below explicitly assume connected host (dist has junk
    value zero between disconnected vertices in Mathlib). -/
def Thick (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {x | ∃ s ∈ S, G.dist x s ≤ r}

def Far (G : SimpleGraph V) (d : ℕ) (S T : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, d < G.dist x y

theorem subset_thick (S : Set V) (r : ℕ) : S ⊆ Thick G S r :=
  fun v hv => ⟨v,hv,by simp⟩

/-- The shortest native path from x into S stays within the chosen thickening. -/
theorem treePath_into_thick (hG : G.IsTree) {S : Set V} {r : ℕ} {x s v : V}
    (hs : s ∈ S) (hd : G.dist x s ≤ r) (hv : v ∈ (treePath hG x s).support) :
    v ∈ Thick G S r := by
  let p := treePath hG x s
  have h1 := SimpleGraph.dist_le (p.dropUntil v hv)
  have h2 := p.length_dropUntil_le_length hv
  have h3 := treePath_length hG x s
  exact ⟨s,hs,by change p.length = G.dist x s at h3; omega⟩

/-- Thickening preserves connectedness in a tree, without assuming convex balls. -/
theorem thick_connected (hG : G.IsTree) {S : Set V}
    (h : WalkConnected G S) (r : ℕ) : WalkConnected G (Thick G S r) := by
  obtain ⟨z,hz⟩ := h.1
  refine ⟨⟨z,subset_thick S r hz⟩,?_⟩
  intro x hx y hy
  obtain ⟨s,hs,hxs⟩ := hx
  obtain ⟨t,ht,hyt⟩ := hy
  obtain ⟨p,hp⟩ := h.2 s hs t ht
  let l := treePath hG x s
  let m := treePath hG y t
  refine ⟨(l.append p).append m.reverse,?_⟩
  intro v hv
  simp only [SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with (hv | hv) | hv
  · exact treePath_into_thick hG hs hxs hv
  · exact subset_thick S r (hp v hv)
  · exact treePath_into_thick hG ht hyt (by simpa using hv)

/-- Two radius-r thickenings are disjoint precisely for separation >2r.
    The reverse implication uses the native shortest path's r-th vertex. -/
theorem thick_disjoint_iff (hG : G.Connected) (S T : Set V) (r : ℕ) :
    Disjoint (Thick G S r) (Thick G T r) ↔ Far G (2*r) S T := by
  constructor
  · intro hd x hx y hy
    by_contra hn
    have hle : G.dist x y ≤ 2*r := Nat.le_of_not_gt hn
    obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist x y
    let v := p.getVert r
    have h1 := SimpleGraph.dist_le (p.take r)
    have h2 := SimpleGraph.dist_le (p.drop r)
    rw [SimpleGraph.Walk.take_length] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    have hx' : G.dist v x ≤ r := by
      rw [SimpleGraph.dist_comm]
      exact h1.trans (inf_le_left)
    have hy' : G.dist v y ≤ r := by
      change G.dist (p.getVert r) y ≤ r
      omega
    exact Set.disjoint_left.mp hd ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  · intro hf
    apply Set.disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,hx,hdx⟩ := hv
    obtain ⟨y,hy,hdy⟩ := hw
    have h := hG.dist_triangle (u := x) (v := v) (w := y)
    rw [show G.dist x v = G.dist v x from SimpleGraph.dist_comm] at h
    have hfar := hf x hx y hy
    omega

/-- Exact tree-host far-apart hitting bound, for arbitrary native connected
    vertex regions. Even d uses exact half-distance thickening, odd d rounds up.
    This is a restricted host theorem, not the general planar-graph conjecture. -/
theorem tree_far_apart [Fintype V] {I : Type*} [DecidableEq I]
    (hG : G.IsTree) (root : V) (S : I → Set V)
    (hS : ∀ i, WalkConnected G (S i))
    (F : Finset I) (d k : ℕ)
    (hn : ∀ P : Finset I, P ⊆ F →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Far G d (S i) (S j)) → P.card < k) :
    ∃ X : Finset V, X.card < k ∧
      ∀ j ∈ F, ∃ x ∈ X, ∃ y ∈ S j, G.dist x y ≤ (d+1)/2 := by
  let r := (d+1)/2
  have hr : d ≤ 2*r := by dsimp [r]; omega
  have hnp : ∀ P : Finset I, P ⊆ F →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (Thick G (S i) r) (Thick G (S j) r)) →
      P.card < k := by
    intro P hPF hpair
    apply hn P hPF
    intro i hi j hj hij x hx y hy
    have h := (thick_disjoint_iff hG.connected (S i) (S j) r).mp
      (hpair i hi j hj hij) x hx y hy
    omega
  obtain ⟨X,hX,hhit⟩ := tree_region_transversal hG root
    (fun i => Thick G (S i) r) (fun i => thick_connected hG (hS i) r) F k hnp
  exact ⟨X,hX,hhit⟩

theorem tree_far_apart_native [Fintype V] {I : Type*} [DecidableEq I]
    (hG : G.IsTree) (root : V) (S : I → Set V)
    (hS : ∀ i, (G.induce (S i)).Connected)
    (F : Finset I) (d k : ℕ)
    (hn : ∀ P : Finset I, P ⊆ F →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Far G d (S i) (S j)) → P.card < k) :
    ∃ X : Finset V, X.card < k ∧
      ∀ j ∈ F, ∃ x ∈ X, ∃ y ∈ S j, G.dist x y ≤ (d+1)/2 :=
  tree_far_apart hG root S (fun i => native_connected_walk (S i) (hS i)) F d k hn

end P088
