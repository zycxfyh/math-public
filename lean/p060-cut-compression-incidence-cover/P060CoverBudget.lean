-- Candidate qualification input: candidate. Exact pin Lean 4.35 / Mathlib 56a0058.
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Finset
namespace P060

/-- Integer cost of a cover of size r in the terminal compression state,
    for the low-neighbourhood cutoff s-1. -/
def budget (s r : ℕ) : ℕ := ∑ j ∈ range s, (r-j)

lemma budget_mono {s r r' : ℕ} (h : r ≤ r') :
    budget s r ≤ budget s r' := by
  unfold budget
  exact sum_le_sum fun j _ => Nat.sub_le_sub_right h j

lemma range_filter_lt (s d : ℕ) :
    (range s).filter (fun j => j < d) = range (min s d) := by
  ext j
  simp only [mem_filter, mem_range, lt_min_iff]

lemma budget_succ (s r : ℕ) :
    budget s (r+1) = budget s r + min s (r+1) := by
  unfold budget
  calc
    (∑ j ∈ range s, (r+1-j)) =
        ∑ j ∈ range s, ((r-j) + if j < r+1 then 1 else 0) := by
          apply sum_congr rfl
          intro j _
          split <;> omega
    _ = (∑ j ∈ range s, (r-j)) + min s (r+1) := by
          rw [sum_add_distrib, ← sum_filter]
          rw [range_filter_lt]
          simp

lemma budget_eq_sum_min (s r : ℕ) :
    budget s r = ∑ i ∈ range r, min (i+1) s := by
  induction r with
  | zero => simp [budget]
  | succ r ih =>
    rw [budget_succ, sum_range_succ, ih, min_comm s (r+1)]

section Rows
variable {I W : Type*} [DecidableEq I] [DecidableEq W]

def mass (S : Finset I) (N : I → Finset W) : ℕ :=
  ∑ i ∈ S, (N i).card

def tall (S : Finset I) (N : I → Finset W) (j : ℕ) : Finset I :=
  S.filter (fun i => j < (N i).card)

/-- Every pair of rows below cutoff has comparable neighbourhoods. -/
def LowChain (S : Finset I) (N : I → Finset W) (s : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, (N i).card < s → (N j).card < s →
    N i ⊆ N j ∨ N j ⊆ N i

def Covers (S : Finset I) (N : I → Finset W)
    (L : Finset I) (R : Finset W) : Prop :=
  ∀ i ∈ S, ∀ w ∈ N i, i ∈ L ∨ w ∈ R

lemma count_layers (S : Finset I) (N : I → Finset W) (s : ℕ) :
    (∑ j ∈ range s, (tall S N j).card) ≤ mass S N := by
  unfold mass
  calc
    (∑ j ∈ range s, (tall S N j).card) =
        ∑ j ∈ range s, ∑ i ∈ S, if j < (N i).card then 1 else 0 := by
          apply sum_congr rfl
          intro j _
          rw [← sum_filter]
          simp [tall]
    _ = ∑ i ∈ S, ∑ j ∈ range s, if j < (N i).card then 1 else 0 :=
      sum_comm
    _ ≤ ∑ i ∈ S, (N i).card := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter, range_filter_lt]
      simpa using min_le_right s (N i).card

lemma short_union (S : Finset I) (N : I → Finset W) {s j : ℕ}
    (hchain : LowChain S N s) (hj : j < s) :
    ∃ R : Finset W, R.card ≤ j ∧
      ∀ i ∈ S, (N i).card ≤ j → N i ⊆ R := by
  let T := S.filter (fun i => (N i).card ≤ j)
  by_cases hT : T.Nonempty
  · obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image T (fun i => (N i).card) hT
    have hv' := mem_filter.mp hv
    refine ⟨N v, hv'.2, ?_⟩
    intro i hi hdi
    have hle := hmax i (mem_filter.mpr ⟨hi,hdi⟩)
    rcases hchain i hi v hv'.1 (hdi.trans_lt hj) (hv'.2.trans_lt hj) with h|h
    · exact h
    · have he : N v = N i :=
        Finset.eq_of_subset_of_card_le h hle
      intro w hw
      rwa [he]
  · refine ⟨∅, by simp, ?_⟩
    intro i hi hdi
    exact False.elim (hT ⟨i,mem_filter.mpr ⟨hi,hdi⟩⟩)

/-- Stronger terminal-state cover budget, corresponding to the independent
    set after the compressions in Chen--Folz--Shan Lemma 2.5. -/
theorem terminal_cover (S : Finset I) (N : I → Finset W) {s : ℕ}
    (hs : 0 < s) (hchain : LowChain S N s) :
    ∃ L : Finset I, ∃ R : Finset W, Covers S N L R ∧
      budget s (L.card+R.card) ≤ mass S N := by
  let f : ℕ → ℕ := fun j => j + (tall S N j).card
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (range s) f
    ⟨0, mem_range.mpr hs⟩
  obtain ⟨R,hR,hshort⟩ := short_union S N hchain (mem_range.mp hj)
  refine ⟨tall S N j,R,?_,?_⟩
  · intro i hi w hw
    by_cases h : j < (N i).card
    · exact Or.inl (mem_filter.mpr ⟨hi,h⟩)
    · exact Or.inr (hshort i hi (by omega) hw)
  · calc
      budget s ((tall S N j).card+R.card) ≤ budget s (f j) :=
        budget_mono (by dsimp [f]; omega)
      _ ≤ ∑ l ∈ range s, (tall S N l).card := by
        unfold budget
        apply sum_le_sum
        intro l hl
        have h := hmin l hl
        dsimp [f] at h ⊢
        omega
      _ ≤ mass S N := count_layers S N s

end Rows
end P060
