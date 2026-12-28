import LovaszWitness
namespace LovaszMin
/-- Removing an edge cannot manufacture a matching in the original graph. -/
theorem matching_remove_original {n} {g : Graph n} {a b d m}
    (h : Matching (removeEdge g a b) d m) : Matching g d m := by
  refine ⟨h.1, ?_⟩
  intro w hw
  rcases h.2 w hw with ⟨hd, hi, he⟩
  exact ⟨hd, hi, (Bool.and_eq_true_iff.mp he).1⟩

/-- A matching of the original graph that uses neither orientation of
 an undirected edge survives removal of that edge. -/
theorem matching_survives {n} {g : Graph n} {a b d m}
    (h : Matching g d m) (hab : m a ≠ b) (hba : m b ≠ a) :
    Matching (removeEdge g a b) d m := by
  refine ⟨h.1, ?_⟩
  intro w hw
  rcases h.2 w hw with ⟨hd, hi, he⟩
  refine ⟨hd, hi, ?_⟩
  change g.adj w (m w) && !(decide ((w = a ∧ m w = b) ∨ (w = b ∧ m w = a))) = true
  have hn : ¬ ((w = a ∧ m w = b) ∨ (w = b ∧ m w = a)) := by
    rintro (⟨hw,hx⟩ | ⟨hw,hx⟩)
    · exact hab (hw ▸ hx)
    · exact hba (hw ▸ hx)
  simp [he, hn]

/-- Minimality forces every edge to occur in the union of any fixed
choice of a perfect matching for each deletion set. -/
theorem chosen_matchings_cover {n} {g : Graph n} {ds : Fin 3 → Option (Fin n)}
    (hmin : Minimal g ds) (ms : Fin 3 → Fin n → Fin n)
    (hm : ∀ i, Matching g (ds i) (ms i)) (a b : Fin n) (he : g.adj a b = true) :
    ∃ i, ms i a = b ∨ ms i b = a := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, hi⟩ := hmin a b he
  exact hi ⟨ms i, matching_survives (hm i)
    (fun h => hn ⟨i, Or.inl h⟩)
    (fun h => hn ⟨i, Or.inr h⟩)⟩

/-- Exact neighbor sets for the small fixed graph, established by covering
all Fin 7 vertices, not by an external graph solver. -/
theorem neigh0 (v : Fin 7) : g7.adj 0 v = true ↔ v = 6 := by
  exact fin7Cases (fun w => g7.adj 0 w = true ↔ w = 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
theorem neigh1 (v : Fin 7) : g7.adj 1 v = true ↔ v = 3 ∨ v = 4 := by
  exact fin7Cases (fun w => g7.adj 1 w = true ↔ w = 3 ∨ w = 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
theorem neigh2 (v : Fin 7) : g7.adj 2 v = true ↔ v = 5 := by
  exact fin7Cases (fun w => g7.adj 2 w = true ↔ w = 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
theorem neigh3 (v : Fin 7) : g7.adj 3 v = true ↔ v = 1 ∨ v = 4 ∨ v = 6 := by
  exact fin7Cases (fun w => g7.adj 3 w = true ↔ w = 1 ∨ w = 4 ∨ w = 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
theorem neigh4 (v : Fin 7) : g7.adj 4 v = true ↔ v = 1 ∨ v = 3 ∨ v = 5 := by
  exact fin7Cases (fun w => g7.adj 4 w = true ↔ w = 1 ∨ w = 3 ∨ w = 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
theorem neigh5 (v : Fin 7) : g7.adj 5 v = true ↔ v = 2 ∨ v = 4 := by
  exact fin7Cases (fun w => g7.adj 5 w = true ↔ w = 2 ∨ w = 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
theorem neigh6 (v : Fin 7) : g7.adj 6 v = true ↔ v = 0 ∨ v = 3 := by
  exact fin7Cases (fun w => g7.adj 6 w = true ↔ w = 0 ∨ w = 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v

theorem force0 (m : Fin 7 → Fin 7) (h : Matching g7 (some 0) m) :
    m 2 = 5 ∧ m 6 = 3 ∧ m 1 = 4 := by
  have h2 := h.2 2 (by decide)
  have e2 := (neigh2 (m 2)).mp h2.2.2
  have e5 := h2.2.1
  rw [e2] at e5
  have h6 := h.2 6 (by decide)
  have e6 : m 6 = 3 := by
    rcases (neigh6 (m 6)).mp h6.2.2 with h0 | h3
    · exact False.elim (h6.1 (congrArg some h0.symm))
    · exact h3
  have e3 := h6.2.1
  rw [e6] at e3
  have h1 := h.2 1 (by decide)
  have e1 : m 1 = 4 := by
    rcases (neigh1 (m 1)).mp h1.2.2 with h3 | h4
    · have he := h1.2.1
      rw [h3, e3] at he
      contradiction
    · exact h4
  exact ⟨e2,e6,e1⟩

theorem force1 (m : Fin 7 → Fin 7) (h : Matching g7 (some 1) m) :
    m 0 = 6 ∧ m 2 = 5 ∧ m 3 = 4 := by
  have h0 := h.2 0 (by decide)
  have h2 := h.2 2 (by decide)
  have e0 := (neigh0 (m 0)).mp h0.2.2
  have e2 := (neigh2 (m 2)).mp h2.2.2
  have e6 := h0.2.1
  rw [e0] at e6
  have h3 := h.2 3 (by decide)
  have e3 : m 3 = 4 := by
    rcases (neigh3 (m 3)).mp h3.2.2 with ha | ha | ha
    · exact False.elim (h3.1 (congrArg some ha.symm))
    · exact ha
    · have he := h3.2.1
      rw [ha,e6] at he
      contradiction
  exact ⟨e0,e2,e3⟩

theorem force2 (m : Fin 7 → Fin 7) (h : Matching g7 (some 2) m) :
    m 0 = 6 ∧ m 5 = 4 ∧ m 1 = 3 := by
  have h0 := h.2 0 (by decide)
  have e0 := (neigh0 (m 0)).mp h0.2.2
  have h5 := h.2 5 (by decide)
  have e5 : m 5 = 4 := by
    rcases (neigh5 (m 5)).mp h5.2.2 with ha | ha
    · exact False.elim (h5.1 (congrArg some ha.symm))
    · exact ha
  have e4 := h5.2.1
  rw [e5] at e4
  have h1 := h.2 1 (by decide)
  have e1 : m 1 = 3 := by
    rcases (neigh1 (m 1)).mp h1.2.2 with ha | ha
    · exact ha
    · have he := h1.2.1
      rw [ha,e4] at he
      contradiction
  exact ⟨e0,e5,e1⟩

theorem forced_remove {n} {g : Graph n} {d : Option (Fin n)} {a b : Fin n}
    (ha : d ≠ some a) (hb : d ≠ some b)
    (hf : ∀ m, Matching g d m → m a = b ∨ m b = a) :
    ¬ Perfect (removeEdge g a b) d := by
  rintro ⟨m, hm⟩
  rcases hf m (matching_remove_original hm) with he | he
  · have h := (hm.2 a ha).2.2
    change g.adj a (m a) && !(decide ((a = a ∧ m a = b) ∨ (a = b ∧ m a = a))) = true at h
    simp [he] at h
  · have h := (hm.2 b hb).2.2
    change g.adj b (m b) && !(decide ((b = a ∧ m b = b) ∨ (b = b ∧ m b = a))) = true at h
    simp [he] at h

theorem g7_minimal : Minimal g7 marks := by
  unfold Minimal
  apply fin7Cases
  all_goals apply fin7Cases
  all_goals intro he
  all_goals try (simp [g7, raw7] at he; done)
  all_goals first
    | exact ⟨0, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force0 m hm).1)⟩
    | exact ⟨0, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force0 m hm).1)⟩
    | exact ⟨0, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force0 m hm).2.1)⟩
    | exact ⟨0, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force0 m hm).2.1)⟩
    | exact ⟨0, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force0 m hm).2.2)⟩
    | exact ⟨0, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force0 m hm).2.2)⟩
    | exact ⟨1, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force1 m hm).1)⟩
    | exact ⟨1, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force1 m hm).1)⟩
    | exact ⟨1, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force1 m hm).2.2)⟩
    | exact ⟨1, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force1 m hm).2.2)⟩
    | exact ⟨2, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force2 m hm).2.1)⟩
    | exact ⟨2, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force2 m hm).2.1)⟩
    | exact ⟨2, forced_remove (by decide) (by decide) (fun m hm => Or.inl (force2 m hm).2.2)⟩
    | exact ⟨2, forced_remove (by decide) (by decide) (fun m hm => Or.inr (force2 m hm).2.2)⟩

theorem seven_vertex_counterexample :
    Admissible g7 marks ∧ Minimal g7 marks ∧ ¬ Bipartite g7 ∧ Violates g7 :=
  ⟨g7_admissible, g7_minimal, g7_nonbipartite, g7_violates⟩
#print axioms seven_vertex_counterexample
#print axioms perfect_iff_pairing
#print axioms g7_admissible
#print axioms g7_nonbipartite
#print axioms g7_violates
#print axioms chosen_matchings_cover
end LovaszMin