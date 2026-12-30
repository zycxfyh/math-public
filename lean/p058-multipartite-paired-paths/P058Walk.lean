import Mathlib.Combinatorics.SimpleGraph.Paths

namespace P058
open SimpleGraph

variable {V C : Type*} (c : V → C)

/-- The actual finite simple graph with edges exactly between distinct parts. -/
def multipartite : SimpleGraph V where
  Adj a b := c a ≠ c b
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

@[simp] theorem adj_mp {a b : V} :
    (multipartite c).Adj a b ↔ c a ≠ c b := Iff.rfl

def Touch (k : C) {a b : V} (p : (multipartite c).Walk a b) : Prop :=
  ∀ e ∈ p.darts, c e.fst = k ∨ c e.snd = k

theorem touch_cons {a b z : V} (h : (multipartite c).Adj a b)
    (p : (multipartite c).Walk b z) (k : C) :
    Touch c k (.cons h p) ↔
      (c a = k ∨ c b = k) ∧ Touch c k p := by
  constructor
  · intro ht
    refine ⟨ht ⟨(a,b),h⟩ (by simp), ?_⟩
    intro d hd
    exact ht d (by simp [hd])
  · rintro ⟨h0,hp⟩ d hd
    rw [SimpleGraph.Walk.darts_cons] at hd
    rcases List.mem_cons.mp hd with rfl | hm
    · exact h0
    · exact hp d hm

/-- A fresh vertex inserts into an edge not touching its color.
    The dependent walk type enforces that both paired endpoints are unchanged. -/
theorem insert_one {a b x : V} (p : (multipartite c).Walk a b)
    (hp : p.IsPath) (hx : x ∉ p.support) (h : ¬ Touch c (c x) p) :
    ∃ q : (multipartite c).Walk a b, q.IsPath ∧
      ∀ v, v ∈ q.support ↔ v = x ∨ v ∈ p.support := by
  classical
  induction p with
  | nil => exact False.elim (h (by simp [Touch]))
  | @cons a d b hadj r ih =>
    have hr : r.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.1
    have ha : a ∉ r.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
    have hxr : x ∉ r.support := fun hm => hx (by simp [hm])
    have hax : a ≠ x := by
      intro he
      exact hx (by simp [he])
    by_cases hend : c a = c x ∨ c d = c x
    · have hn : ¬ Touch c (c x) r :=
        fun ht => h ((touch_cons c hadj r (c x)).mpr ⟨hend, ht⟩)
      obtain ⟨t, ht, hmem⟩ := ih hr hxr hn
      refine ⟨.cons hadj t, ?_, ?_⟩
      · exact (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
          ⟨ht, fun hm => (hmem a).mp hm |>.elim hax ha⟩
      · intro v
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, hmem]
        tauto
    · push_neg at hend
      have h1 : (multipartite c).Adj a x := hend.1
      have h2 : (multipartite c).Adj x d := Ne.symm hend.2
      let t : (multipartite c).Walk x b := .cons h2 r
      have ht : t.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hr, hxr⟩
      refine ⟨.cons h1 t, ?_, ?_⟩
      · apply (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
        exact ⟨ht, by simpa [t] using And.intro hax ha⟩
      · intro v
        simp only [t, SimpleGraph.Walk.support_cons, List.mem_cons]
        tauto

/-- Two different leftover colors touching every edge can insert together.
    Freshness of both vertices is essential. -/
theorem insert_two {a b x y : V} (p : (multipartite c).Walk a b)
    (hp : p.IsPath) (hab : a ≠ b) (hx : x ∉ p.support) (hy : y ∉ p.support)
    (hxy : c x ≠ c y) (htx : Touch c (c x) p) (hty : Touch c (c y) p) :
    ∃ q : (multipartite c).Walk a b, q.IsPath ∧
      ∀ v, v ∈ q.support ↔ v = x ∨ v = y ∨ v ∈ p.support := by
  classical
  have hxy' : x ≠ y := fun he => hxy (congrArg c he)
  cases p with
  | nil => exact False.elim (hab rfl)
  | @cons a d b hadj r =>
    have hr : r.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.1
    have ha : a ∉ r.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hp |>.2
    have hxr : x ∉ r.support := fun hm => hx (by simp [hm])
    have hyr : y ∉ r.support := fun hm => hy (by simp [hm])
    have hax : a ≠ x := fun he => hx (by simp [he])
    have hay : a ≠ y := fun he => hy (by simp [he])
    have hcx := ((touch_cons c hadj r (c x)).mp htx).1
    have hcy := ((touch_cons c hadj r (c y)).mp hty).1
    rcases hcx with hxa | hxd
    · have hyd : c d = c y := hcy.resolve_left (fun hya => hxy (hxa.symm.trans hya))
      have h1 : (multipartite c).Adj a y := by simpa [hxa] using hxy
      have h2 : (multipartite c).Adj y x := Ne.symm hxy
      have h3 : (multipartite c).Adj x d := by simpa [hyd] using hxy
      let t : (multipartite c).Walk y b := .cons h2 (.cons h3 r)
      have ht0 : (SimpleGraph.Walk.cons h3 r).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hr, hxr⟩
      have ht : t.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
        ⟨ht0, by simpa using And.intro (Ne.symm hxy') hyr⟩
      exact ⟨.cons h1 t,
        (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
          ⟨ht, by simpa [t, and_assoc] using And.intro hay (And.intro hax ha)⟩,
        fun v => by simp only [t, SimpleGraph.Walk.support_cons, List.mem_cons]; tauto⟩
    · have hya : c a = c y := hcy.resolve_right (fun hyd => hxy (hxd.symm.trans hyd))
      have h1 : (multipartite c).Adj a x := by simpa [hya] using Ne.symm hxy
      have h2 : (multipartite c).Adj x y := hxy
      have h3 : (multipartite c).Adj y d := by simpa [hxd] using Ne.symm hxy
      let t : (multipartite c).Walk x b := .cons h2 (.cons h3 r)
      have ht0 : (SimpleGraph.Walk.cons h3 r).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hr, hyr⟩
      have ht : t.IsPath := (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
        ⟨ht0, by simpa using And.intro hxy' hxr⟩
      exact ⟨.cons h1 t,
        (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
          ⟨ht, by simpa [t, and_assoc] using And.intro hax (And.intro hay ha)⟩,
        fun v => by simp only [t, SimpleGraph.Walk.support_cons, List.mem_cons]; tauto⟩

end P058
