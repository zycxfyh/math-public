import P058Walk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace P058
open SimpleGraph
open scoped BigOperators

variable {V C : Type*} [DecidableEq V] [DecidableEq C] (c : V → C)

def supportSet {a b : V} (w : (multipartite c).Walk a b) : Finset V :=
  w.support.toFinset

def indicator (k : C) (v : V) : ℕ := if c v = k then 1 else 0

def colorCard (k : C) (s : Finset V) : ℕ :=
  (s.filter (fun v => c v = k)).card

theorem colorCard_insert (k : C) (s : Finset V) (x : V) (hx : x ∉ s) :
    colorCard c k (insert x s) = colorCard c k s + indicator c k x := by
  by_cases h : c x = k
  · have he : (insert x s).filter (fun v => c v = k) =
        insert x (s.filter (fun v => c v = k)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hvk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hv, hvk⟩
      · rintro (rfl | ⟨hv, hvk⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hv, hvk⟩
    simp [colorCard, he, indicator, h, hx]
  · have he : (insert x s).filter (fun v => c v = k) =
        s.filter (fun v => c v = k) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, hvk⟩
        · exact False.elim (h hvk)
        · exact ⟨hv, hvk⟩
      · rintro ⟨hv, hvk⟩
        exact ⟨Or.inr hv, hvk⟩
    simp [colorCard, he, indicator, h]

@[simp] theorem supportSet_cons {a b z : V} (h : (multipartite c).Adj a b)
    (p : (multipartite c).Walk b z) :
    supportSet c (.cons h p) = insert a (supportSet c p) := by
  ext v
  simp [supportSet]

theorem fresh_head {a b z : V} {h : (multipartite c).Adj a b}
    {p : (multipartite c).Walk b z}
    (hp : (SimpleGraph.Walk.cons h p).IsPath) :
    a ∉ supportSet c p := by
  simpa [supportSet] using
    ((SimpleGraph.Walk.cons_isPath_iff h p).mp hp).2

theorem edge_indicator_le {a b : V} (k : C) (h : (multipartite c).Adj a b) :
    indicator c k a + indicator c k b ≤ 1 := by
  change c a ≠ c b at h
  by_cases ha : c a = k <;> by_cases hb : c b = k
  · exact False.elim (h (ha.trans hb.symm))
  all_goals simp [indicator, ha, hb]

theorem edge_indicator_eq {a b : V} (k : C) (h : (multipartite c).Adj a b)
    (ht : c a = k ∨ c b = k) :
    indicator c k a + indicator c k b = 1 := by
  change c a ≠ c b at h
  rcases ht with ha | hb
  · have hn : c b ≠ k := fun e => h (ha.trans e.symm)
    simp [indicator, ha, hn]
  · have hn : c a ≠ k := fun e => h (e.trans hb.symm)
    simp [indicator, hb, hn]

/-- Endpoint-correct color incidence inequality for every native simple path. -/
theorem incidence_le {a b : V} (w : (multipartite c).Walk a b)
    (hw : w.IsPath) (k : C) :
    2 * colorCard c k (supportSet c w) + 1 ≤
      (supportSet c w).card + indicator c k a + indicator c k b := by
  induction w with
  | @nil u => by_cases h : c u = k <;> simp [supportSet, colorCard, indicator, Finset.filter_singleton, h]
  | @cons a d b h w ih =>
    have hwt := (SimpleGraph.Walk.cons_isPath_iff h w).mp hw |>.1
    have hf := fresh_head c hw
    have ht := ih hwt
    have he := edge_indicator_le c k h
    rw [supportSet_cons, colorCard_insert c k _ _ hf, Finset.card_insert_of_notMem hf]
    omega

/-- Equality precisely when all edges touch the given color (the converse is not needed). -/
theorem incidence_touch {a b : V} (w : (multipartite c).Walk a b)
    (hw : w.IsPath) (k : C) (ht : Touch c k w) :
    2 * colorCard c k (supportSet c w) + 1 =
      (supportSet c w).card + indicator c k a + indicator c k b := by
  induction w with
  | @nil u => by_cases h : c u = k <;> simp [supportSet, colorCard, indicator, Finset.filter_singleton, h]
  | @cons a d b h w ih =>
    have hwt := (SimpleGraph.Walk.cons_isPath_iff h w).mp hw |>.1
    have hf := fresh_head c hw
    obtain ⟨he0, ht0⟩ := (touch_cons c h w k).mp ht
    have htail := ih hwt ht0
    have he := edge_indicator_eq c k h he0
    rw [supportSet_cons, colorCard_insert c k _ _ hf, Finset.card_insert_of_notMem hf]
    omega

end P058
