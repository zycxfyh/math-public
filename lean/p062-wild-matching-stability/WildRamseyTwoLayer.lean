import WildRamseyMaximumBridge

namespace WildRamseyTwoLayer
open Classical WildRamseyOrderedBlocks WildRamseySameColour WildRamseyMaximumBridge
noncomputable section
variable {X Y : Type*}

/-- The literal paper's deletion-connected matching immune property. -/
def MatchingImmune (H : SimpleGraph Y) : Prop :=
  ∀ M : H.Subgraph,M.IsMatching → (H.deleteEdges M.edgeSet).Connected

def MatchingCross (H : SimpleGraph Y) (p : Y→Bool) : Prop :=
  ∀ x y z,H.Adj x y → H.Adj x z → p x≠p y → p x≠p z → y=z

def NoMatchingCut (H : SimpleGraph Y) : Prop :=
  ∀ p : Y→Bool,MatchingCross H p → ∀x y,p x=p y

def Nonbipartite (H : SimpleGraph Y) : Prop :=
  ∀ p : Y→Bool,∃ x y,H.Adj x y ∧ p x=p y

def crossSubgraph (H : SimpleGraph Y) (p : Y→Bool) : H.Subgraph where
  verts := {x | ∃ y,H.Adj x y ∧ p x≠p y}
  Adj x y := H.Adj x y ∧ p x≠p y
  adj_sub := fun h=>h.1
  edge_vert := fun h=>⟨_,h⟩
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩

theorem cross_is_matching (H : SimpleGraph Y) (p : Y→Bool) (hp : MatchingCross H p) :
    (crossSubgraph H p).IsMatching := by
  intro x hx
  obtain ⟨y,hy⟩ := hx
  exact ⟨y,hy,fun z hz=>hp x z y hz.1 hy.1 hz.2 hy.2⟩

theorem connected_implies_constant (G : SimpleGraph Y) (p : Y→Bool)
    (hc : G.Connected) (hp : ∀ x y,G.Adj x y→p x=p y) :
    ∀x y,p x=p y := by
  intro x y
  obtain ⟨w⟩ := hc.preconnected x y
  induction w with
  | nil => rfl
  | cons h w ih => exact (hp _ _ h).trans ih

theorem immunity_no_matching_cut (H : SimpleGraph Y) (hH : MatchingImmune H) :
    NoMatchingCut H := by
  intro p hp
  let M := crossSubgraph H p
  apply connected_implies_constant (H.deleteEdges M.edgeSet) p (hH M (cross_is_matching H p hp))
  intro x y h
  by_contra he
  have ha := SimpleGraph.deleteEdges_adj.mp h
  have hm : M.Adj x y := ⟨ha.1,he⟩
  exact ha.2 (SimpleGraph.Subgraph.mem_edgeSet.mpr hm)

/-- Two disjoint copies of X with the exact pair matching. -/
def flipLayer : Sum X X→Sum X X
  | .inl x => .inr x
  | .inr x => .inl x

def side : Sum X X→Bool
  | .inl _ => false
  | .inr _ => true

def coord : Sum X X→X
  | .inl x => x
  | .inr x => x

theorem flip_inv : Function.Involutive (flipLayer : Sum X X→Sum X X) := by
  intro a
  cases a <;> rfl

theorem flip_ne (a : Sum X X) : flipLayer a≠a := by
  cases a <;> simp [flipLayer]

theorem flip_side (a : Sum X X) : side (flipLayer a)≠side a := by
  cases a <;> simp [side,flipLayer]

theorem equal_side_coord {a b : Sum X X} (hs : side a=side b) (hc : coord a=coord b) : a=b := by
  cases a <;> cases b <;> simp [side,coord] at * <;> assumption

def layerColour {k : ℕ} (c : X→X→Fin k) : Sum X X→Sum X X→Fin (k+1)
  | .inl x, .inl y => (c x y).castSucc
  | .inr x, .inr y => (c x y).castSucc
  | _,_ => Fin.last k

theorem layer_sym {k : ℕ} (c : X→X→Fin k) (hc : ∀x y,c x y=c y x) :
    ∀a b,layerColour c a b=layerColour c b a := by
  intro a b
  cases a <;> cases b <;> simp [layerColour,hc]

theorem layer_same {k : ℕ} (c : X→X→Fin k) {a b : Sum X X}
    (hs : side a=side b) : layerColour c a b=(c (coord a) (coord b)).castSucc := by
  cases a <;> cases b <;> simp [side,coord,layerColour] at *

theorem layer_cross {k : ℕ} (c : X→X→Fin k) {a b : Sum X X}
    (hs : side a≠side b) : layerColour c a b=Fin.last k := by
  cases a <;> cases b <;> simp [side,layerColour] at *

def LayerEdge {k : ℕ} (c : X→X→Fin k) (i : Fin (k+1)) (a b : Sum X X) : Prop :=
  a≠b ∧ (layerColour c a b=i ∨ flipLayer a=b)

theorem last_edges_cross {k : ℕ} (c : X→X→Fin k) {a b : Sum X X}
    (h : LayerEdge c (Fin.last k) a b) : side a≠side b := by
  intro hs
  rcases h.2 with hc|hf
  · rw [layer_same c hs] at hc
    have hh := congrArg Fin.val hc
    have hlt := (c (coord a) (coord b)).isLt
    change (c (coord a) (coord b)).val=k at hh
    omega
  · exact flip_side a (hf.symm ▸ hs.symm)

theorem old_cross_is_wild {k : ℕ} (c : X→X→Fin k) (i : Fin k)
    {a b : Sum X X} (h : LayerEdge c i.castSucc a b) (hs : side a≠side b) :
    flipLayer a=b := by
  rcases h.2 with hc|hw
  · rw [layer_cross c hs] at hc
    have hh := congrArg Fin.val hc
    have hlt := i.isLt
    change k=i.val at hh
    omega
  · exact hw

theorem old_same_colour {k : ℕ} (c : X→X→Fin k) (i : Fin k)
    {a b : Sum X X} (h : LayerEdge c i.castSucc a b) (hs : side a=side b) :
    c (coord a) (coord b)=i := by
  rcases h.2 with hc|hw
  · rw [layer_same c hs] at hc
    exact Fin.ext (congrArg (fun z : Fin (k+1)=>z.val) hc)
  · exact False.elim (flip_side a (hw.symm ▸ hs.symm))

/-- No colour contains a copy in the doubled construction. In the new
    colour every edge crosses the bipartition; in an old colour all crossing
    edges are paired wild edges, hence constitute a matching cut unless
    the embedded graph lies entirely in one layer. -/
theorem layer_bad {k : ℕ} (H : SimpleGraph Y) (hn : Nonbipartite H) (hi : NoMatchingCut H)
    (c : X→X→Fin k) (hc : ∀x y,c x y=c y x)
    (hbad : ∀ i : Fin k,¬Embeds H (colourGraph c hc i)) (i : Fin (k+1)) :
    ¬∃ f : Y→Sum X X,Function.Injective f ∧
      ∀ x y,H.Adj x y→LayerEdge c i (f x) (f y) := by
  rintro ⟨f,hf,ha⟩
  by_cases hlast : i=Fin.last k
  · subst i
    obtain ⟨x,y,hxy,hs⟩ := hn (side∘f)
    exact last_edges_cross c (ha x y hxy) hs
  · have hil : i.val<k := by
      by_contra h
      apply hlast
      apply Fin.ext
      have hb := i.isLt
      change i.val=k
      omega
    let j : Fin k := ⟨i.val,hil⟩
    have hji : j.castSucc=i := Fin.ext rfl
    have ha' (x y : Y) (hxy : H.Adj x y) : LayerEdge c j.castSucc (f x) (f y) := by
      rw [hji]
      exact ha x y hxy
    have hcut : MatchingCross H (side∘f) := by
      intro x y z hxy hxz hsy hsz
      have hy := old_cross_is_wild c j (ha' x y hxy) hsy
      have hz := old_cross_is_wild c j (ha' x z hxz) hsz
      exact hf (hy.symm.trans hz)
    have hs := hi (side∘f) hcut
    apply hbad j
    refine ⟨coord∘f,?_,?_⟩
    · intro x y h
      exact hf (equal_side_coord (hs x y) h)
    · intro x y hxy
      exact ⟨fun h=>H.ne_of_adj hxy (hf (equal_side_coord (hs x y) h)),
        old_same_colour c j (ha' x y hxy) (hs x y)⟩

/-- Native finite threshold version of W(k+1)>2n if R(k)>n. The wild
    input is a verified maximum subgraph matching, not a designated
    unrelated relation. The finite equivalence makes its actual host Fin(2n). -/
theorem two_layer_bad (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (k n : ℕ) (hbad : ¬RamseyAt H k n) :
    ¬WildRamseyAt H (k+1) (2*n) := by
  classical
  intro hr
  unfold RamseyAt at hbad
  push_neg at hbad
  obtain ⟨c,hc,hcBad⟩ := hbad
  let e : Fin (2*n) ≃ Sum (Fin n) (Fin n) := Fintype.equivOfCardEq (by simp; omega)
  let p (a : Fin (2*n)) := e.symm (flipLayer (e a))
  have hp : Function.Involutive p := by
    intro a
    simp only [p,Equiv.apply_symm_apply,flip_inv (e a),Equiv.symm_apply_apply]
  have hpn (a : Fin (2*n)) : p a≠a := by
    intro h
    apply flip_ne (e a)
    simpa [p] using congrArg e h
  let M := mateMatching p hp hpn
  have hm : Maximum M := mate_maximum p hp hpn
  let C (a b : Fin (2*n)) := layerColour c (e a) (e b)
  have hC (a b : Fin (2*n)) : C a b=C b a := layer_sym c hc _ _
  obtain ⟨i,f,hf,ha⟩ := hr M hm C hC
  apply layer_bad H hn (immunity_no_matching_cut H hi) c hc hcBad i
  refine ⟨e∘f,e.injective.comp hf,?_⟩
  intro x y hxy
  have hh := ha x y hxy
  refine ⟨fun h=>hh.1 (e.injective h),?_⟩
  rcases hh.2 with h|h
  · exact Or.inl h
  · apply Or.inr
    change p (f x)=f y at h
    simpa [p] using congrArg e h

#print axioms cross_is_matching
#print axioms connected_implies_constant
#print axioms immunity_no_matching_cut
#print axioms layer_bad
#print axioms two_layer_bad
end
end WildRamseyTwoLayer
