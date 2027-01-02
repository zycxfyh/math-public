import Q810ModularWeight

namespace Q810.ModularChallenge
open SimpleGraph
universe u v
variable {V : Type u} [LinearOrder V] [Fintype V]
variable {I : Type v} [DecidableEq I] [Fintype I]

def occupiedLabel (f : V → I) (T : Finset V) (x : Q810.Part T) :
    Q810.Part (T.image f) :=
  ⟨f x.val,Finset.mem_image_of_mem f x.property⟩

theorem reachable_to_occupied (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : SameQuotient f Q G) (T : Finset V) {x y : Q810.Part T}
    (hr : (G.induce (T : Set V)).Reachable x y) :
    (Q.induce (T.image f : Set I)).Reachable (occupiedLabel f T x) (occupiedLabel f T y) := by
  have hstep {a b : Q810.Part T} (ha : (G.induce (T : Set V)).Adj a b) :
      (Q.induce (T.image f : Set I)).Reachable
        (occupiedLabel f T a) (occupiedLabel f T b) := by
    have ha' : G.Adj a.val b.val := ha
    by_cases he : f a.val = f b.val
    · have he' : occupiedLabel f T a = occupiedLabel f T b := Subtype.ext he
      rw [he']
    · have hb : (Q.induce (T.image f : Set I)).Adj (occupiedLabel f T a) (occupiedLabel f T b) :=
        (hG a.val b.val he).mp ha'
      exact hb.reachable
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons ha p ih => exact (hstep ha).trans ih

theorem reachable_from_occupied (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : SameQuotient f Q G) (T : Finset V) {x y : Q810.Part T}
    (hne : f x.val ≠ f y.val)
    (hr : (Q.induce (T.image f : Set I)).Reachable (occupiedLabel f T x) (occupiedLabel f T y)) :
    (G.induce (T : Set V)).Reachable x y := by
  classical
  have hex (i : Q810.Part (T.image f)) :
      ∃ z : Q810.Part T, f z.val = i.val := by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp i.property
    exact ⟨⟨z,hz⟩,he⟩
  let r : Q810.Part (T.image f) → Q810.Part T := fun i =>
    if i = occupiedLabel f T x then x
    else if i = occupiedLabel f T y then y else Classical.choose (hex i)
  have hxy : occupiedLabel f T x ≠ occupiedLabel f T y :=
    fun h => hne (congrArg Subtype.val h)
  have hsec (i : Q810.Part (T.image f)) : f (r i).val = i.val := by
    by_cases hx : i = occupiedLabel f T x
    · subst i
      simp [r,occupiedLabel]
    · by_cases hy : i = occupiedLabel f T y
      · subst i
        simp [r,hx,occupiedLabel,hne.symm]
      · simp only [r,if_neg hx,if_neg hy]
        exact Classical.choose_spec (hex i)
  let hom : (Q.induce (T.image f : Set I)) →g (G.induce (T : Set V)) :=
    { toFun := r
      map_rel' := by
        intro a b ha
        have ha' : Q.Adj a.val b.val := ha
        have he : Q.Adj (f (r a).val) (f (r b).val) := by
          rw [hsec a,hsec b]
          exact ha'
        exact (hG (r a).val (r b).val he.ne).mpr he }
  have hx : r (occupiedLabel f T x) = x := by simp [r]
  have hy : r (occupiedLabel f T y) = y := by simp [r,hxy.symm]
  have hh : (G.induce (T : Set V)).Reachable (r (occupiedLabel f T x)) (r (occupiedLabel f T y)) :=
    SimpleGraph.Reachable.map hom hr
  simpa only [hx,hy] using hh

theorem cross_query_iff_occupied (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : SameQuotient f Q G) (q : Q810.Query V) (hne : f q.left ≠ f q.right) :
    Q810.connected G q ↔
      (Q.induce (q.kept.image f : Set I)).Reachable
        (occupiedLabel f q.kept ⟨q.left,q.left_mem⟩)
        (occupiedLabel f q.kept ⟨q.right,q.right_mem⟩) :=
  ⟨reachable_to_occupied f Q G hG q.kept,
    reachable_from_occupied f Q G hG q.kept hne⟩

theorem connected_of_occupied_neighbor (f : V → I) (Q : SimpleGraph I)
    (G : SimpleGraph V) (hG : SameQuotient f Q G) (i : I) (q : Q810.Query V)
    (hl : f q.left = i) (hr : f q.right = i)
    (z : V) (hz : z ∈ q.kept) (ha : Q.Adj i (f z)) :
    Q810.connected G q := by
  let T := q.kept
  let u : Q810.Part T := ⟨q.left,q.left_mem⟩
  let v : Q810.Part T := ⟨q.right,q.right_mem⟩
  let w : Q810.Part T := ⟨z,hz⟩
  have h1 : Q.Adj (f q.left) (f z) := hl.symm ▸ ha
  have h2 : Q.Adj (f q.right) (f z) := hr.symm ▸ ha
  have hu : (G.induce (T : Set V)).Adj u w := (hG q.left z h1.ne).mpr h1
  have hv : (G.induce (T : Set V)).Adj v w := (hG q.right z h2.ne).mpr h2
  exact hu.reachable.trans hv.symm.reachable

theorem retained_adj_same (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : NoCrossAdd f Q G) (i : I) (T : Finset V)
    (hn : ∀ z ∈ T, ¬ Q.Adj i (f z)) {a b : Q810.Part T}
    (ha : (G.induce (T : Set V)).Adj a b) : f a.val = i ↔ f b.val = i := by
  constructor
  · intro hx
    by_contra hy
    have he : f a.val ≠ f b.val := fun h => hy (h.symm.trans hx)
    have h := hG a.val b.val he ha
    rw [hx] at h
    exact hn b.val b.property h
  · intro hy
    by_contra hx
    have he : f b.val ≠ f a.val := fun h => hx (h.symm.trans hy)
    have h := hG b.val a.val he ha.symm
    rw [hy] at h
    exact hn a.val a.property h

theorem retained_reachable_same (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : NoCrossAdd f Q G) (i : I) (T : Finset V)
    (hn : ∀ z ∈ T, ¬ Q.Adj i (f z)) {a b : Q810.Part T}
    (hr : (G.induce (T : Set V)).Reachable a b) : f a.val = i ↔ f b.val = i := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons ha p ih => exact (retained_adj_same f Q G hG i T hn ha).trans ih

theorem sameQuotient_noCrossAdd (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : SameQuotient f Q G) : NoCrossAdd f Q G :=
  fun x y hne ha => (hG x y hne).mp ha

theorem connected_retain_block (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : NoCrossAdd f Q G) (i : I) (q : Q810.Query V)
    (hl : q.left ∈ blockSet f i) (hr : q.right ∈ blockSet f i)
    (hn : ∀ z ∈ q.kept, ¬ Q.Adj i (f z)) :
    Q810.connected G q ↔ Q810.connected G (Q810.retainIn (blockSet f i) q hl hr) := by
  let T := q.kept
  let A := blockSet f i
  let J := G.induce (T : Set V)
  let l : Q810.Part T := ⟨q.left,q.left_mem⟩
  let r : Q810.Part T := ⟨q.right,q.right_mem⟩
  let Z : Set (Q810.Part T) := {z | z.val ∈ A}
  constructor
  · intro hc
    have hh : J.Reachable l r := hc
    obtain ⟨p⟩ := hh
    have hall : ∀ x ∈ p.support, x ∈ Z := by
      intro x hx
      have he : J.Reachable l x :=
        SimpleGraph.Walk.reachable_of_mem_support (w := p) p.start_mem_support hx
      exact (mem_blockSet f i x.val).mpr
        ((retained_reachable_same f Q G hG i T hn he).mp ((mem_blockSet f i q.left).mp hl))
    let hom : (J.induce Z) →g G.induce ((T ∩ A : Finset V) : Set V) :=
      { toFun := fun z => ⟨z.val.val,Finset.mem_inter.mpr ⟨z.val.property,z.property⟩⟩
        map_rel' := fun e => e }
    exact ⟨(p.induce Z hall).map hom⟩
  · intro hc
    let hom : G.induce ((T ∩ A : Finset V) : Set V) →g J :=
      { toFun := fun z => ⟨z.val,(Finset.mem_inter.mp z.property).1⟩
        map_rel' := fun e => e }
    exact SimpleGraph.Reachable.map hom hc

end Q810.ModularChallenge
