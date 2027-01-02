import Q810CounterexampleAttachmentModel

namespace Q810.Counterexample
open SimpleGraph Finset

theorem blockOf_left_iff {n : ℕ} (z : Label n) :
    blockOf z=0 ↔ ∃ v : Fin n, leftLabel v=z := by
  constructor
  · intro h
    cases he:(labelEquiv n).symm z with
    | inl a =>
      cases a with
      | inl v =>
        refine ⟨v,?_⟩
        exact ((congrArg (labelEquiv n) he).symm.trans ((labelEquiv n).apply_symm_apply z))
      | inr v =>
        simp [blockOf,he] at h
    | inr i =>
      have hi:i=0∨i=1:=by omega
      rcases hi with rfl|rfl <;> simp [blockOf,he] at h
  · rintro ⟨v,rfl⟩
    simp

theorem blockOf_right_iff {n : ℕ} (z : Label n) :
    blockOf z=3 ↔ ∃ v : Fin n, rightLabel v=z := by
  constructor
  · intro h
    cases he:(labelEquiv n).symm z with
    | inl a =>
      cases a with
      | inl v =>
        simp [blockOf,he] at h
      | inr v =>
        refine ⟨v,?_⟩
        exact ((congrArg (labelEquiv n) he).symm.trans ((labelEquiv n).apply_symm_apply z))
    | inr i =>
      have hi:i=0∨i=1:=by omega
      rcases hi with rfl|rfl <;> simp [blockOf,he] at h
  · rintro ⟨v,rfl⟩
    simp

theorem graphG_adj_cases {n : ℕ} (Y : CoverData n) (x y : Label n) :
    (graphG Y).Adj x y ↔
      (attachments Y).Adj x y ∨
      (SimpleGraph.edge (leftLabel Y.root) (midB n)).Adj x y ∨
      (SimpleGraph.edge (midB n) (midC n)).Adj x y ∨
      (SimpleGraph.edge (midC n) (rightLabel Y.root)).Adj x y := by
  simp [graphG,SimpleGraph.sup_adj,or_assoc]

theorem attachments_adj_left {n : ℕ} (Y : CoverData n) (u v : Fin n) :
    (attachments Y).Adj (leftLabel u) (leftLabel v) ↔ Y.G.Adj u v := by
  rw [attachments,SimpleGraph.sup_adj]
  constructor
  · rintro (h|h)
    · obtain ⟨_,a,b,hab,ha,hb⟩:=(SimpleGraph.map_adj' leftLabel Y.G _ _).mp h
      rwa [leftLabel_inj n ha,leftLabel_inj n hb] at hab
    · obtain ⟨_,a,b,hab,ha,hb⟩:=(SimpleGraph.map_adj' rightLabel Y.G _ _).mp h
      have hh:=congrArg (@blockOf n) ha
      simp at hh
  · intro h
    exact Or.inl ((SimpleGraph.map_adj' leftLabel Y.G _ _).mpr
      ⟨fun he=>h.ne (leftLabel_inj n he),u,v,h,rfl,rfl⟩)

theorem attachments_adj_right {n : ℕ} (Y : CoverData n) (u v : Fin n) :
    (attachments Y).Adj (rightLabel u) (rightLabel v) ↔ Y.G.Adj u v := by
  rw [attachments,SimpleGraph.sup_adj]
  constructor
  · rintro (h|h)
    · obtain ⟨_,a,b,hab,ha,hb⟩:=(SimpleGraph.map_adj' leftLabel Y.G _ _).mp h
      have hh:=congrArg (@blockOf n) ha
      simp at hh
    · obtain ⟨_,a,b,hab,ha,hb⟩:=(SimpleGraph.map_adj' rightLabel Y.G _ _).mp h
      rwa [rightLabel_inj n ha,rightLabel_inj n hb] at hab
  · intro h
    exact Or.inr ((SimpleGraph.map_adj' rightLabel Y.G _ _).mpr
      ⟨fun he=>h.ne (rightLabel_inj n he),u,v,h,rfl,rfl⟩)

theorem graphG_adj_left {n : ℕ} (Y : CoverData n) (u v : Fin n) :
    (graphG Y).Adj (leftLabel u) (leftLabel v) ↔ Y.G.Adj u v := by
  rw [graphG_adj_cases,attachments_adj_left]
  constructor
  · rintro (h|h|h|h)
    · exact h
    all_goals
      rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,hb⟩|⟨ha,hb⟩,_⟩
      all_goals
        have ha' := congrArg (@blockOf n) ha
        have hb' := congrArg (@blockOf n) hb
        simp at ha' hb'
  · exact Or.inl

theorem graphG_adj_right {n : ℕ} (Y : CoverData n) (u v : Fin n) :
    (graphG Y).Adj (rightLabel u) (rightLabel v) ↔ Y.G.Adj u v := by
  rw [graphG_adj_cases,attachments_adj_right]
  constructor
  · rintro (h|h|h|h)
    · exact h
    all_goals
      rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,hb⟩|⟨ha,hb⟩,_⟩
      all_goals
        have ha' := congrArg (@blockOf n) ha
        have hb' := congrArg (@blockOf n) hb
        simp at ha' hb'
  · exact Or.inl

/-- Any edge crossing the left copy is exactly its root-to-b edge. -/
theorem graphG_left_cross {n : ℕ} (Y : CoverData n) {u v : Label n}
    (h:(graphG Y).Adj u v) (hu:blockOf u=0) (hv:blockOf v≠0) :
    u=leftLabel Y.root ∧ v=midB n := by
  rw [graphG_adj_cases] at h
  rcases h with h|h|h|h
  · exact (hv ((attachments_adj_block Y h).symm.trans hu)).elim
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,hb⟩|⟨ha,hb⟩,_⟩
    · exact ⟨ha,hb⟩
    · have hh:=congrArg (@blockOf n) ha
      simp [hu] at hh
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,_⟩|⟨ha,_⟩,_⟩
    all_goals
      have hh:=congrArg (@blockOf n) ha
      simp [hu] at hh
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,_⟩|⟨ha,_⟩,_⟩
    all_goals
      have hh:=congrArg (@blockOf n) ha
      simp [hu] at hh

/-- Any edge crossing the right copy is exactly its root-to-c edge. -/
theorem graphG_right_cross {n : ℕ} (Y : CoverData n) {u v : Label n}
    (h:(graphG Y).Adj u v) (hu:blockOf u=3) (hv:blockOf v≠3) :
    u=rightLabel Y.root ∧ v=midC n := by
  rw [graphG_adj_cases] at h
  rcases h with h|h|h|h
  · exact (hv ((attachments_adj_block Y h).symm.trans hu)).elim
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,_⟩|⟨ha,_⟩,_⟩
    all_goals
      have hh:=congrArg (@blockOf n) ha
      simp [hu] at hh
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,_⟩|⟨ha,_⟩,_⟩
    all_goals
      have hh:=congrArg (@blockOf n) ha
      simp [hu] at hh
  · rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨ha,hb⟩|⟨ha,hb⟩,_⟩
    · have hh:=congrArg (@blockOf n) ha
      simp [hu] at hh
    · exact ⟨ha,hb⟩

/-- A predicate preserved along every retained edge is preserved by native
retained connectivity. -/
theorem sameComp_preserves {V : Type*} {K : SimpleGraph V} {S : Finset V}
    (F : V→Prop) (h : ∀ u v, u∈S → v∈S → K.Adj u v → (F u↔F v))
    {x y : V} (hr:sameComp K S x y) : F x↔F y := by
  obtain ⟨hx,hy,hr⟩:=hr
  obtain ⟨p⟩:=hr
  have step {a b : (S:Set V)} (he : (K.induce (S:Set V)).Adj a b) :
      F a.val↔F b.val := h _ _ a.property b.property he
  have aux {a b : (S:Set V)} (w : (K.induce (S:Set V)).Walk a b) :
      F a.val↔F b.val := by
    induction w with
    | nil => rfl
    | cons ha p ih => exact (step ha).trans ih
  exact aux p

theorem left_isolated_on_absence {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (ha:leftLabel Y.root∉S ∨ midB n∉S)
    {x y : Label n} (h:sameComp (graphG Y) S x y) :
    blockOf x=0 ↔ blockOf y=0 := by
  apply sameComp_preserves (fun z=>blockOf z=0) _ h
  intro u v hu hv he
  constructor
  · intro hb
    by_contra hnot
    obtain ⟨ha',hb'⟩:=graphG_left_cross Y he hb hnot
    rw [ha'] at hu
    rw [hb'] at hv
    exact ha.elim (fun h=>h hu) (fun h=>h hv)
  · intro hb
    by_contra hnot
    obtain ⟨ha',hb'⟩:=graphG_left_cross Y he.symm hb hnot
    rw [ha'] at hv
    rw [hb'] at hu
    exact ha.elim (fun h=>h hv) (fun h=>h hu)

theorem right_isolated_on_absence {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (ha:rightLabel Y.root∉S ∨ midC n∉S)
    {x y : Label n} (h:sameComp (graphG Y) S x y) :
    blockOf x=3 ↔ blockOf y=3 := by
  apply sameComp_preserves (fun z=>blockOf z=3) _ h
  intro u v hu hv he
  constructor
  · intro hb
    by_contra hnot
    obtain ⟨ha',hb'⟩:=graphG_right_cross Y he hb hnot
    rw [ha'] at hu
    rw [hb'] at hv
    exact ha.elim (fun h=>h hu) (fun h=>h hv)
  · intro hb
    by_contra hnot
    obtain ⟨ha',hb'⟩:=graphG_right_cross Y he.symm hb hnot
    rw [ha'] at hv
    rw [hb'] at hu
    exact ha.elim (fun h=>h hv) (fun h=>h hu)

#print axioms graphG_adj_left
#print axioms graphG_adj_right
#print axioms graphG_left_cross
#print axioms graphG_right_cross
#print axioms left_isolated_on_absence
#print axioms right_isolated_on_absence
end Q810.Counterexample
