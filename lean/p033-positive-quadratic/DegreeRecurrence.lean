import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
namespace PositiveQuadratic
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Linear and ordered quadratic supports. The nonempty condition excludes
    zero coordinates; the polynomials have no constant terms. -/
structure Support where
  L : ι → Finset ι
  Q : ι → Finset (ι × ι)
  nonempty : ∀ i, (L i).Nonempty ∨ (Q i).Nonempty

namespace Support
variable (S : Support (ι := ι))
def step (d : ι → ℕ) (i : ι) : ℕ :=
  max ((S.L i).sup d) ((S.Q i).sup (fun p => d p.1 + d p.2))

theorem linear_le_step (d : ι → ℕ) {i j : ι} (h : j ∈ S.L i) :
    d j ≤ S.step d i :=
  (Finset.le_sup h).trans (le_max_left _ _)

theorem quadratic_le_step (d : ι → ℕ) {i : ι} {p : ι × ι} (h : p ∈ S.Q i) :
    d p.1 + d p.2 ≤ S.step d i :=
  (Finset.le_sup (f := fun p : ι × ι => d p.1+d p.2) h).trans (le_max_right _ _)

theorem step_le_of_constraints {d b : ι → ℕ}
    (hL : ∀ i j, j ∈ S.L i → d j ≤ b i)
    (hQ : ∀ i p, p ∈ S.Q i → d p.1+d p.2 ≤ b i) :
    ∀ i, S.step d i ≤ b i := by
  intro i
  exact max_le (Finset.sup_le (hL i)) (Finset.sup_le (hQ i))

theorem step_mono : Monotone S.step := by
  intro a b hab
  apply S.step_le_of_constraints
  · intro i j h
    exact (hab j).trans (S.linear_le_step b h)
  · intro i p h
    exact (add_le_add (hab p.1) (hab p.2)).trans (S.quadratic_le_step b h)

def degrees (S : Support (ι := ι)) : ℕ → ι → ℕ
  | 0 => fun _ => 1
  | k+1 => S.step (degrees S k)

theorem degrees_monotone : Monotone S.degrees := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero =>
    intro i
    rcases S.nonempty i with ⟨j,hj⟩|⟨p,hp⟩
    · exact S.linear_le_step (fun _ => 1) hj
    · exact (by decide : 1 ≤ 1+1).trans (S.quadratic_le_step (fun _ => 1) hp)
  | succ k ih => exact S.step_mono ih

theorem degrees_positive (k : ℕ) (i : ι) : 1 ≤ S.degrees k i :=
  S.degrees_monotone (Nat.zero_le k) i

def feasible (w : ι → ℕ) : Prop :=
  (∀ i, 1 ≤ w i) ∧
  (∀ i j, j ∈ S.L i → w j ≤ w i) ∧
  (∀ i p, p ∈ S.Q i → w p.1+w p.2 ≤ w i)

theorem degrees_le_feasible (w : ι → ℕ) (hw : S.feasible w) :
    ∀ k i, S.degrees k i ≤ w i := by
  intro k
  induction k with
  | zero => exact hw.1
  | succ k ih =>
    exact (S.step_mono ih).trans (S.step_le_of_constraints hw.2.1 hw.2.2)

theorem feasible_of_bounded (h : ∃ B : ℕ, ∀ k i, S.degrees k i ≤ B) :
    ∃ w : ι → ℕ, S.feasible w := by
  rcases h with ⟨B,hB⟩
  let w (i : ι) : ℕ := sSup (Set.range (fun k => S.degrees k i))
  have hb (i : ι) : BddAbove (Set.range (fun k => S.degrees k i)) :=
    ⟨B,by rintro _ ⟨k,rfl⟩; exact hB k i⟩
  have hwle (k : ℕ) (i : ι) : S.degrees k i ≤ w i :=
    le_csSup (hb i) ⟨k,rfl⟩
  have hwa (i : ι) : ∃ k, S.degrees k i = w i :=
    Nat.sSup_mem (Set.range_nonempty _) (hb i)
  refine ⟨w,⟨fun i => hwle 0 i,?_,?_⟩⟩
  · intro i j hj
    obtain ⟨k,hk⟩ := hwa j
    rw [← hk]
    exact (S.linear_le_step (S.degrees k) hj).trans (hwle (k+1) i)
  · intro i p hp
    obtain ⟨a,ha⟩ := hwa p.1
    obtain ⟨b,hb'⟩ := hwa p.2
    have h1 : w p.1 ≤ S.degrees (max a b) p.1 :=
      ha ▸ S.degrees_monotone (le_max_left a b) p.1
    have h2 : w p.2 ≤ S.degrees (max a b) p.2 :=
      hb' ▸ S.degrees_monotone (le_max_right a b) p.2
    exact (add_le_add h1 h2).trans
      ((S.quadratic_le_step (S.degrees (max a b)) hp).trans (hwle (max a b+1) i))

def weightRank (w : ι → ℕ) (i : ι) : ℕ :=
  (Finset.univ.filter (fun j => w j < w i)).card

theorem weightRank_mono {w : ι → ℕ} {i j : ι} (h : w j ≤ w i) :
    weightRank w j ≤ weightRank w i := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_lt_of_le (Finset.mem_filter.mp hx).2 h⟩

theorem weightRank_strict {w : ι → ℕ} {i j : ι} (h : w j < w i) :
    weightRank w j < weightRank w i := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (Finset.mem_filter.mp hx).2 h⟩
  · intro he
    have hj : j ∈ Finset.univ.filter (fun x => w x < w i) := by simp [h]
    rw [← he] at hj
    exact (lt_irrefl _ (Finset.mem_filter.mp hj).2)

theorem weightRank_lt_card (w : ι → ℕ) (i : ι) :
    weightRank w i < Fintype.card ι := by
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro he
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ _
  rw [← he] at hi
  exact (lt_irrefl _ (Finset.mem_filter.mp hi).2)

theorem compressed_feasible (w : ι → ℕ) (hw : S.feasible w) :
    S.feasible (fun i => 2 ^ weightRank w i) := by
  refine ⟨fun _ => Nat.one_le_pow _ _ (by decide),?_,?_⟩
  · intro i j hj
    exact Nat.pow_le_pow_right (by decide) (weightRank_mono (hw.2.1 i j hj))
  · intro i p hp
    have h := hw.2.2 i p hp
    have hj : w p.1 < w i := by have := hw.1 p.2; omega
    have hl : w p.2 < w i := by have := hw.1 p.1; omega
    let a := max (weightRank w p.1) (weightRank w p.2)
    have ha : a+1 ≤ weightRank w i := by
      have h1 := weightRank_strict hj
      have h2 := weightRank_strict hl
      exact Nat.succ_le_of_lt (max_lt h1 h2)
    calc
      2 ^ weightRank w p.1 + 2 ^ weightRank w p.2 ≤ 2 ^ a + 2 ^ a :=
        add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      _ = 2 ^ (a+1) := by rw [pow_succ]; omega
      _ ≤ 2 ^ weightRank w i := Nat.pow_le_pow_right (by decide) ha

/-- For non-cancelling quadratic degree recurrences, boundedness is
    equivalent to feasibility of positive weights, and implies the
    explicit uniform bound 2^(n-1) for n coordinates. -/
theorem bounded_iff_feasible :
    (∃ B : ℕ, ∀ k i, S.degrees k i ≤ B) ↔ ∃ w : ι → ℕ, S.feasible w := by
  constructor
  · exact S.feasible_of_bounded
  · rintro ⟨w,hw⟩
    refine ⟨2^(Fintype.card ι-1),?_⟩
    intro k i
    have hr := weightRank_lt_card w i
    exact (S.degrees_le_feasible _ (S.compressed_feasible w hw) k i).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem bounded_degree_sharp_upper (h : ∃ B : ℕ, ∀ k i, S.degrees k i ≤ B) :
    ∀ k i, S.degrees k i ≤ 2^(Fintype.card ι-1) := by
  obtain ⟨w,hw⟩ := S.feasible_of_bounded h
  intro k i
  have hr := weightRank_lt_card w i
  exact (S.degrees_le_feasible _ (S.compressed_feasible w hw) k i).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
#print axioms bounded_iff_feasible
#print axioms bounded_degree_sharp_upper
end Support
end PositiveQuadratic



