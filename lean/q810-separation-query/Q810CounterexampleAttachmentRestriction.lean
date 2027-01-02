import Q810CounterexampleAttachmentCuts

namespace Q810.Counterexample
open SimpleGraph Finset

noncomputable def leftRetained {n : ℕ} (S : Finset (Label n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => leftLabel i ∈ S

noncomputable def rightRetained {n : ℕ} (S : Finset (Label n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => rightLabel i ∈ S

@[simp] theorem mem_leftRetained {n : ℕ} (S : Finset (Label n)) (i : Fin n) :
    i ∈ leftRetained S ↔ leftLabel i ∈ S := by
  simp [leftRetained]

@[simp] theorem mem_rightRetained {n : ℕ} (S : Finset (Label n)) (i : Fin n) :
    i ∈ rightRetained S ↔ rightLabel i ∈ S := by
  simp [rightRetained]

/-- A retained path is preserved by a map allowed to contract edges. -/
private theorem retained_map_stutter {A B : Type*} {P : SimpleGraph A}
    {Q : SimpleGraph B} {S : Finset A} {T : Finset B} (f : A → B)
    (hmem : ∀ a, a ∈ S → f a ∈ T)
    (hstep : ∀ a b, a ∈ S → b ∈ S → P.Adj a b →
      f a = f b ∨ Q.Adj (f a) (f b)) {x y : A}
    (h : sameComp P S x y) : sameComp Q T (f x) (f y) := by
  have aux : ∀ {a b : (S : Set A)}, (P.induce (S : Set A)).Walk a b →
      sameComp Q T (f a.val) (f b.val) := by
    intro a b p
    induction p with
    | @nil a =>
      exact attachRel_refl (hmem a.val a.property)
    | @cons a b c ha p ih =>
      rcases hstep a.val b.val a.property b.property ha with he|he
      · rw [he]
        exact ih
      · exact attachRel_trans (attachRel_edge (hmem a.val a.property)
          (hmem b.val b.property) he) ih
  obtain ⟨hx,hy,⟨p⟩⟩ := h
  exact aux p

/-- Single-port attachment restriction. The retraction is anchored at the
port when retained, and at the starting endpoint otherwise. Edges outside
the copy contract; every crossing retained edge must touch the port. -/
private theorem retained_restriction {A B : Type*} {P : SimpleGraph A}
    {Q : SimpleGraph B} (f : A → B) (hf : Function.Injective f)
    (r : A) (S : Finset B) (T : Finset A)
    (hmem : ∀ a, a ∈ T ↔ f a ∈ S)
    (hadj : ∀ a b, Q.Adj (f a) (f b) ↔ P.Adj a b)
    (hcross : ∀ {a z}, Q.Adj (f a) z → (¬ ∃ i, f i = z) → a = r)
    (u v : A) : sameComp Q S (f u) (f v) ↔ sameComp P T u v := by
  classical
  constructor
  · intro h
    have hu : f u ∈ S := h.choose
    let anchor : A := if f r ∈ S then r else u
    let back : B → A := fun z =>
      if hz : ∃ i, f i = z then Classical.choose hz else anchor
    have hanchor : anchor ∈ T := by
      by_cases hr : f r ∈ S
      · simpa [anchor,hr] using (hmem r).mpr hr
      · simpa [anchor,hr] using (hmem u).mpr hu
    have hback (a : A) : back (f a) = a := by
      have he : ∃ i, f i = f a := ⟨a,rfl⟩
      change (if hz : ∃ i, f i = f a then Classical.choose hz else anchor) = a
      rw [dif_pos he]
      exact hf (Classical.choose_spec he)
    have hout (z : B) (hz : ¬ ∃ i, f i = z) : back z = anchor := by
      change (if hw : ∃ i, f i = z then Classical.choose hw else anchor) = anchor
      rw [dif_neg hz]
    have hbmem : ∀ z, z ∈ S → back z ∈ T := by
      intro z hz
      by_cases he : ∃ i, f i = z
      · obtain ⟨a,rfl⟩ := he
        rw [hback]
        exact (hmem a).mpr hz
      · rw [hout z he]
        exact hanchor
    have hbstep : ∀ z w, z ∈ S → w ∈ S → Q.Adj z w →
        back z = back w ∨ P.Adj (back z) (back w) := by
      intro z w hz hw he
      by_cases hzi : ∃ i, f i = z
      · obtain ⟨a,rfl⟩ := hzi
        by_cases hwi : ∃ i, f i = w
        · obtain ⟨b,rfl⟩ := hwi
          rw [hback,hback]
          exact Or.inr ((hadj a b).mp he)
        · have ha : a = r := hcross he hwi
          subst a
          left
          rw [hback,hout w hwi]
          simp [anchor,hz]
      · by_cases hwi : ∃ i, f i = w
        · obtain ⟨b,rfl⟩ := hwi
          have hb : b = r := hcross he.symm hzi
          subst b
          left
          rw [hout z hzi,hback]
          simp [anchor,hw]
        · left
          rw [hout z hzi,hout w hwi]
    have hh := retained_map_stutter back hbmem hbstep h
    simpa only [hback] using hh
  · intro h
    exact retained_map_stutter f (fun a ha => (hmem a).mp ha)
      (fun a b _ _ he => Or.inr ((hadj a b).mpr he)) h

private theorem mapped_edge_adj {A B : Type*} (f : A → B)
    (hf : Function.Injective f) (x y a b : A) :
    (SimpleGraph.edge (f x) (f y)).Adj (f a) (f b) ↔
      (SimpleGraph.edge x y).Adj a b := by
  rw [SimpleGraph.edge_adj,SimpleGraph.edge_adj]
  simp only [ne_eq,hf.eq_iff]

private theorem retained_component_card {A B : Type*} {P : SimpleGraph A}
    {Q : SimpleGraph B} (f : A → B) (hf : Function.Injective f)
    (S : Finset B) (T : Finset A) (u : A)
    (hmem : ∀ a, a ∈ T ↔ f a ∈ S)
    (hconn : ∀ a, sameComp P T u a → sameComp Q S (f u) (f a)) :
    compSize P T u ≤ compSize Q S (f u) := by
  classical
  let e : A ↪ B := ⟨f,hf⟩
  let F := T.filter (fun a => sameComp P T u a)
  let G := S.filter (fun z => sameComp Q S (f u) z)
  have hsub : F.map e ⊆ G := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    have ha' := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    exact ⟨(hmem a).mp ha'.1,hconn a ha'.2⟩
  change F.card ≤ G.card
  calc
    F.card = (F.map e).card := by simp
    _ ≤ G.card := Finset.card_le_card hsub


private theorem left_cross_index {n : ℕ} (Y : CoverData n) {a : Fin n}
    {z : Label n} (h : (graphG Y).Adj (leftLabel a) z)
    (hz : ¬ ∃ i, leftLabel i = z) : a = Y.root := by
  have hz' : blockOf z ≠ 0 := fun he => hz ((blockOf_left_iff z).mp he)
  exact leftLabel_inj n (graphG_left_cross Y h (by simp) hz').1

theorem sameComp_left_iff {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (u v : Fin n) :
    sameComp (graphG Y) S (leftLabel u) (leftLabel v) ↔
      sameComp Y.G (leftRetained S) u v :=
  retained_restriction leftLabel (leftLabel_inj n) Y.root S (leftRetained S)
    (mem_leftRetained S) (graphG_adj_left Y) (left_cross_index Y) u v

theorem sameComp_left_delete_iff {n : ℕ} (Y : CoverData n)
    (S : Finset (Label n)) (u v x y : Fin n) :
    sameComp (graphG Y \ SimpleGraph.edge (leftLabel x) (leftLabel y))
      S (leftLabel u) (leftLabel v) ↔
    sameComp (Y.G \ SimpleGraph.edge x y) (leftRetained S) u v := by
  apply retained_restriction leftLabel (leftLabel_inj n) Y.root S (leftRetained S)
    (mem_leftRetained S)
  · intro a b
    change ((graphG Y).Adj (leftLabel a) (leftLabel b) ∧
      ¬ (SimpleGraph.edge (leftLabel x) (leftLabel y)).Adj (leftLabel a) (leftLabel b)) ↔
      (Y.G.Adj a b ∧ ¬ (SimpleGraph.edge x y).Adj a b)
    rw [graphG_adj_left Y, mapped_edge_adj leftLabel (leftLabel_inj n)]
  · intro a z h hz
    exact left_cross_index Y h.1 hz

theorem compSize_left_le {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (u : Fin n) :
    compSize Y.G (leftRetained S) u ≤ compSize (graphG Y) S (leftLabel u) :=
  retained_component_card leftLabel (leftLabel_inj n) S (leftRetained S) u
    (mem_leftRetained S) (fun a => (sameComp_left_iff Y S u a).mpr)

theorem compSize_left_delete_le {n : ℕ} (Y : CoverData n)
    (S : Finset (Label n)) (u x y : Fin n) :
    compSize (Y.G \ SimpleGraph.edge x y) (leftRetained S) u ≤
    compSize (graphG Y \ SimpleGraph.edge (leftLabel x) (leftLabel y))
      S (leftLabel u) :=
  retained_component_card leftLabel (leftLabel_inj n) S (leftRetained S) u
    (mem_leftRetained S) (fun a => (sameComp_left_delete_iff Y S u a x y).mpr)

private theorem right_cross_index {n : ℕ} (Y : CoverData n) {a : Fin n}
    {z : Label n} (h : (graphG Y).Adj (rightLabel a) z)
    (hz : ¬ ∃ i, rightLabel i = z) : a = Y.root := by
  have hz' : blockOf z ≠ 3 := fun he => hz ((blockOf_right_iff z).mp he)
  exact rightLabel_inj n (graphG_right_cross Y h (by simp) hz').1

theorem sameComp_right_iff {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (u v : Fin n) :
    sameComp (graphG Y) S (rightLabel u) (rightLabel v) ↔
      sameComp Y.G (rightRetained S) u v :=
  retained_restriction rightLabel (rightLabel_inj n) Y.root S (rightRetained S)
    (mem_rightRetained S) (graphG_adj_right Y) (right_cross_index Y) u v

theorem sameComp_right_delete_iff {n : ℕ} (Y : CoverData n)
    (S : Finset (Label n)) (u v x y : Fin n) :
    sameComp (graphG Y \ SimpleGraph.edge (rightLabel x) (rightLabel y))
      S (rightLabel u) (rightLabel v) ↔
    sameComp (Y.G \ SimpleGraph.edge x y) (rightRetained S) u v := by
  apply retained_restriction rightLabel (rightLabel_inj n) Y.root S (rightRetained S)
    (mem_rightRetained S)
  · intro a b
    change ((graphG Y).Adj (rightLabel a) (rightLabel b) ∧
      ¬ (SimpleGraph.edge (rightLabel x) (rightLabel y)).Adj (rightLabel a) (rightLabel b)) ↔
      (Y.G.Adj a b ∧ ¬ (SimpleGraph.edge x y).Adj a b)
    rw [graphG_adj_right Y, mapped_edge_adj rightLabel (rightLabel_inj n)]
  · intro a z h hz
    exact right_cross_index Y h.1 hz

theorem compSize_right_le {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (u : Fin n) :
    compSize Y.G (rightRetained S) u ≤ compSize (graphG Y) S (rightLabel u) :=
  retained_component_card rightLabel (rightLabel_inj n) S (rightRetained S) u
    (mem_rightRetained S) (fun a => (sameComp_right_iff Y S u a).mpr)

theorem compSize_right_delete_le {n : ℕ} (Y : CoverData n)
    (S : Finset (Label n)) (u x y : Fin n) :
    compSize (Y.G \ SimpleGraph.edge x y) (rightRetained S) u ≤
    compSize (graphG Y \ SimpleGraph.edge (rightLabel x) (rightLabel y))
      S (rightLabel u) :=
  retained_component_card rightLabel (rightLabel_inj n) S (rightRetained S) u
    (mem_rightRetained S) (fun a => (sameComp_right_delete_iff Y S u a x y).mpr)
/-- Exact local native connectivity within either attachment, unchanged or
with one private/internal edge removed. This is a required theorem. -/
def AttachmentRestrictionGoal : Prop :=
  ∀ n : ℕ, ∀ Y : CoverData n, ∀ S : Finset (Label n), ∀ u v x y : Fin n,
    (sameComp (graphG Y) S (leftLabel u) (leftLabel v) ↔
      sameComp Y.G (leftRetained S) u v) ∧
    (sameComp (graphG Y \ SimpleGraph.edge (leftLabel x) (leftLabel y))
        S (leftLabel u) (leftLabel v) ↔
      sameComp (Y.G \ SimpleGraph.edge x y) (leftRetained S) u v) ∧
    (sameComp (graphG Y) S (rightLabel u) (rightLabel v) ↔
      sameComp Y.G (rightRetained S) u v) ∧
    (sameComp (graphG Y \ SimpleGraph.edge (rightLabel x) (rightLabel y))
        S (rightLabel u) (rightLabel v) ↔
      sameComp (Y.G \ SimpleGraph.edge x y) (rightRetained S) u v)

/-- Four actual cardinal lower interfaces via injection of local components. -/
def AttachmentCompLowerGoal : Prop :=
  ∀ n : ℕ, ∀ Y : CoverData n, ∀ S : Finset (Label n), ∀ u x y : Fin n,
    compSize Y.G (leftRetained S) u≤compSize (graphG Y) S (leftLabel u) ∧
    compSize (Y.G \ SimpleGraph.edge x y) (leftRetained S) u≤
      compSize (graphG Y \ SimpleGraph.edge (leftLabel x) (leftLabel y)) S (leftLabel u) ∧
    compSize Y.G (rightRetained S) u≤compSize (graphG Y) S (rightLabel u) ∧
    compSize (Y.G \ SimpleGraph.edge x y) (rightRetained S) u≤
      compSize (graphG Y \ SimpleGraph.edge (rightLabel x) (rightLabel y)) S (rightLabel u)


theorem attachment_restriction : AttachmentRestrictionGoal := by
  intro n Y S u v x y
  exact ⟨sameComp_left_iff Y S u v, sameComp_left_delete_iff Y S u v x y,
    sameComp_right_iff Y S u v, sameComp_right_delete_iff Y S u v x y⟩

theorem attachment_comp_lower : AttachmentCompLowerGoal := by
  intro n Y S u x y
  exact ⟨compSize_left_le Y S u, compSize_left_delete_le Y S u x y,
    compSize_right_le Y S u, compSize_right_delete_le Y S u x y⟩

#print axioms sameComp_left_iff
#print axioms sameComp_left_delete_iff
#print axioms sameComp_right_iff
#print axioms sameComp_right_delete_iff
#print axioms compSize_left_le
#print axioms compSize_left_delete_le
#print axioms compSize_right_le
#print axioms compSize_right_delete_le
#print axioms attachment_restriction
#print axioms attachment_comp_lower

end Q810.Counterexample
