import OPL181WeightedCore

namespace OPL181

/-- Undirected edges are listed once. The budget theorem needs only an edge witness
    for each adjacency, not any unproved graph or solver claim. -/
structure BudgetEdge where
  left : Vertex
  right : Vertex
  cost : Nat
  deriving DecidableEq

def eraseVertex (R : List Vertex) (x : Vertex) : List Vertex :=
  R.filter (fun y => decide (y ≠ x))

theorem mem_eraseVertex_iff {R : List Vertex} {x y : Vertex} :
    y ∈ eraseVertex R x ↔ y ∈ R ∧ y ≠ x := by
  simp [eraseVertex]

def edgeActive (R : List Vertex) (e : BudgetEdge) : Prop :=
  e.left ∈ R ∧ e.right ∈ R

instance (R : List Vertex) (e : BudgetEdge) : Decidable (edgeActive R e) := by
  unfold edgeActive
  infer_instance

def edgeTerm (R : List Vertex) (e : BudgetEdge) : Nat :=
  if edgeActive R e then e.cost else 0

def edgeBudget : List BudgetEdge → List Vertex → Nat
  | [], _ => 0
  | e::es, R => edgeTerm R e + edgeBudget es R

theorem edgeTerm_mono (R S : List Vertex) (e : BudgetEdge)
    (h : ∀ v ∈ R, v ∈ S) : edgeTerm R e ≤ edgeTerm S e := by
  unfold edgeTerm
  by_cases hr : edgeActive R e
  · have hs : edgeActive S e := ⟨h e.left hr.1,h e.right hr.2⟩
    rw [if_pos hr,if_pos hs]
  · rw [if_neg hr]
    exact Nat.zero_le _

theorem edgeBudget_mono (es : List BudgetEdge) (R S : List Vertex)
    (h : ∀ v ∈ R, v ∈ S) : edgeBudget es R ≤ edgeBudget es S := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact Nat.add_le_add (edgeTerm_mono R S e h) ih

/-- Removing a used vertex from the budget removes at least the weight of any
    supplied incident active edge. Further edges may also disappear. -/
theorem edgeBudget_remove (es : List BudgetEdge) (R : List Vertex)
    (x : Vertex) (e : BudgetEdge) (he : e ∈ es)
    (ha : edgeActive R e) (hx : e.left = x ∨ e.right = x) :
    e.cost + edgeBudget es (eraseVertex R x) ≤ edgeBudget es R := by
  have hsub : ∀ v ∈ eraseVertex R x, v ∈ R :=
    fun _ h => (mem_eraseVertex_iff.mp h).1
  induction es with
  | nil => simp at he
  | cons f fs ih =>
    rcases List.mem_cons.mp he with h|h
    · subst f
      have hdead : ¬ edgeActive (eraseVertex R x) e := by
        intro h'
        rcases hx with hL|hR
        · exact (mem_eraseVertex_iff.mp h'.1).2 hL
        · exact (mem_eraseVertex_iff.mp h'.2).2 hR
      have hm := edgeBudget_mono fs (eraseVertex R x) R hsub
      simp only [edgeBudget,edgeTerm,if_neg hdead,if_pos ha,Nat.zero_add]
      omega
    · have ht := ih h
      have hm := edgeTerm_mono (eraseVertex R x) R f hsub
      simp only [edgeBudget]
      omega

/-- Every nonrepeating path supported on R spends at most its undirected
    edge budget. Proof charges a traversed edge and then erases its first vertex. -/
theorem pathWeight_le_edgeBudget (es : List BudgetEdge)
    (hE : ∀ a b : Vertex, b ∈ neighbors a →
      ∃ e ∈ es, ((e.left=a ∧ e.right=b) ∨ (e.left=b ∧ e.right=a)) ∧
        e.cost = edgeWeight a b)
    (p R : List Vertex) (hn : p.Nodup)
    (hc : p.IsChain (fun a b => b ∈ neighbors a))
    (hR : ∀ v ∈ p, v ∈ R) : pathWeight p ≤ edgeBudget es R := by
  induction p generalizing R with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons y r =>
      have hpair := List.isChain_cons_cons.mp hc
      have hnd := List.nodup_cons.mp hn
      obtain ⟨e,he,hend,hw⟩ := hE x y hpair.1
      have hxR := hR x (by simp)
      have hyR := hR y (by simp)
      have ha : edgeActive R e := by
        unfold edgeActive
        rcases hend with h|h
        · rw [h.1,h.2]
          exact ⟨hxR,hyR⟩
        · rw [h.1,h.2]
          exact ⟨hyR,hxR⟩
      have hinc : e.left=x ∨ e.right=x := by
        rcases hend with h|h
        · exact Or.inl h.1
        · exact Or.inr h.2
      have htailR : ∀ v ∈ y::r, v ∈ eraseVertex R x := by
        intro v hv
        apply mem_eraseVertex_iff.mpr
        exact ⟨hR v (by simp [hv]),fun h => hnd.1 (h ▸ hv)⟩
      have ht := ih (eraseVertex R x) hnd.2 hpair.2 htailR
      have hb := edgeBudget_remove es R x e he ha hinc
      simp only [pathWeight]
      omega

end OPL181
