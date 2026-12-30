-- UNCOMPILED: literal rectangle adapter to native qualified finite read model.
import RangeParityAmbiguityBridge
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RangeParityLinear
open scoped BigOperators

abbrev Grid (n : Nat) := Fin n × Fin n
abbrev Occupancy (m : Nat) := Fin m → ZMod 2

structure Box (n : Nat) where
  loX : Fin n
  hiX : Fin n
  loY : Fin n
  hiY : Fin n

def Box.contains {n : Nat} (r : Box n) (p : Grid n) : Prop :=
  r.loX ≤ p.1 ∧ p.1 ≤ r.hiX ∧ r.loY ≤ p.2 ∧ p.2 ≤ r.hiY

instance {n : Nat} (r : Box n) (p : Grid n) : Decidable (r.contains p) := by
  unfold Box.contains
  infer_instance

-- e is injective: every occupancy bit names a distinct physical grid point.
def pointSet {m n : Nat} (e : Fin m ↪ Grid n) (x : Occupancy m) :
    Finset (Grid n) :=
  (Finset.univ.filter (fun i => x i = 1)).map e

theorem pointSet_legal {m n : Nat} (hm : m ≤ n)
    (e : Fin m ↪ Grid n) (x : Occupancy m) :
    (pointSet e x).card ≤ n := by
  rw [pointSet, Finset.card_map]
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => x i = 1)
  exact Nat.le_trans (by simpa using h) hm

theorem pointSet_mem {m n : Nat} (e : Fin m ↪ Grid n)
    (x : Occupancy m) (i : Fin m) :
    e i ∈ pointSet e x ↔ x i = 1 := by
  simp only [pointSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hji⟩
    rwa [e.injective hji] at hj
  · intro h
    exact ⟨i, h, rfl⟩

theorem pointSet_injective {m n : Nat} (e : Fin m ↪ Grid n) :
    Function.Injective (pointSet e) := by
  intro x y h
  funext i
  have h1 : x i = 1 ↔ y i = 1 := by
    rw [← pointSet_mem e x i, ← pointSet_mem e y i, h]
  have bit : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
  exact bit (x i) (y i) h1

def rectIndices {m n : Nat} (e : Fin m ↪ Grid n) (r : Box n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => r.contains (e i))

def countInBox {n : Nat} (r : Box n) (P : Finset (Grid n)) : Nat :=
  (P.filter r.contains).card

def rectangleForm {m n : Nat} (e : Fin m ↪ Grid n) (r : Box n) :
    Form (Occupancy m) where
  toFun x := ∑ i ∈ rectIndices e r, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem count_eq_indices {m n : Nat} (e : Fin m ↪ Grid n) (r : Box n)
    (x : Occupancy m) :
    countInBox r (pointSet e x) = ((rectIndices e r).filter (fun i => x i = 1)).card := by
  rw [countInBox, pointSet, Finset.filter_map, Finset.card_map]
  congr 1
  ext i
  simp [rectIndices, and_comm]

theorem zmod2_sum_count {m : Nat} (s : Finset (Fin m)) (x : Occupancy m) :
    (∑ i ∈ s, x i) = (((s.filter (fun i => x i = 1)).card : Nat) : ZMod 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases hb (x i) with h | h
    · have hs : (insert i s).filter (fun j => x j = 1) = s.filter (fun j => x j = 1) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [hi, h]
        · simp [hj]
      rw [hs, Finset.sum_insert hi, h, zero_add, ih]
    · have hs : (insert i s).filter (fun j => x j = 1) =
          insert i (s.filter (fun j => x j = 1)) := by
        ext j
        by_cases hj : j = i
        · subst j; simp [h]
        · simp [hj]
      have hn : i ∉ s.filter (fun j => x j = 1) := by simp [hi]
      rw [hs, Finset.sum_insert hi, h, ih, Finset.card_insert_of_notMem hn, Nat.cast_add]
      simp [add_comm]

theorem rectangleForm_eq_count {m n : Nat} (e : Fin m ↪ Grid n) (r : Box n)
    (x : Occupancy m) :
    rectangleForm e r x = (countInBox r (pointSet e x) : ZMod 2) := by
  rw [count_eq_indices]
  change (∑ i ∈ rectIndices e r, x i) = _
  exact zmod2_sum_count (rectIndices e r) x

-- Applies earlier exact finite-card theorem to the literal rectangle answer.
-- Legality uses m≤n; no occupancy truncation, and the mapping is injective.
theorem literal_grid_uniform_bound {m n : Nat} (hm : m ≤ n)
    (e : Fin m ↪ Grid n) (r : Box n) (T : ReadTree (Occupancy m))
    [DecidablePred (ambiguous T (rectangleForm e r))] :
    (∀ x, (pointSet e x).card ≤ n) ∧
    (Function.Injective (pointSet e)) ∧
    (Finset.univ.filter (ambiguous T (rectangleForm e r))).card ≤
      2 * (Finset.univ.filter (fun x => (countInBox r (pointSet e x) : ZMod 2) ≠ T.run x)).card := by
  refine ⟨pointSet_legal hm e, pointSet_injective e, ?_⟩
  simpa only [rectangleForm_eq_count] using uniform_ambiguous_bound T (rectangleForm e r)

end RangeParityLinear
