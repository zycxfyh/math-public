import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
P062: actual native case 52a3a198e80ba892bee41422.
First independent small finite leaf. No historical P062 objects imported.
Definitions/target conclusions are exact instances of frozen statement-only spec
6ae63bba23807c7e76d0e65ac9d25617a4c61b5791f0d32f0ecb71a4dfd4f69c.
-/
namespace WildRamseyIndependentFeedbackSpec
open Classical
open scoped BigOperators
noncomputable section

universe u

def degreeOn {X : Type u} (A : SimpleGraph X) (U : Finset X) (x : X) : ℕ :=
  (U.filter (A.Adj x)).card

def degreeSum {X : Type u} (A : SimpleGraph X) (U : Finset X) : ℕ :=
  ∑ x ∈ U, degreeOn A U x

def common {X : Type u} (A : SimpleGraph X) (U P : Finset X) : Finset X :=
  U.filter (fun v => ∀ x ∈ P, A.Adj x v)

def independentOn {X : Type u} (A : SimpleGraph X) (P : Finset X) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ¬ A.Adj x y

variable {X : Type u} [DecidableEq X]

def degree_sum_erase_goal : Prop :=
  ∀ (A : SimpleGraph X) (U : Finset X) (x : X), x ∈ U →
    degreeSum A U = degreeSum A (U.erase x) + 2*degreeOn A U x

def dense_induced_goal : Prop :=
  ∀ (A : SimpleGraph X) (U : Finset X) (D : ℕ),
    U.Nonempty → 0 < D → 2*D*U.card ≤ degreeSum A U →
    ∃ H : Finset X, H ⊆ U ∧ H.Nonempty ∧
      ∀ x ∈ H, D ≤ degreeOn A H x

def common_disjoint_goal : Prop :=
  ∀ (A : SimpleGraph X) (H P : Finset X), Disjoint P (common A H P)

theorem degreeOn_erase (A : SimpleGraph X) (U : Finset X) (x v : X)
    (hx : x ∈ U) :
    degreeOn A U v = degreeOn A (U.erase x) v + (if A.Adj v x then 1 else 0) := by
  classical
  have hfilter : (U.erase x).filter (A.Adj v) = (U.filter (A.Adj v)).erase x := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  unfold degreeOn
  rw [hfilter]
  by_cases h : A.Adj v x
  · have hm : x ∈ U.filter (A.Adj v) := Finset.mem_filter.mpr ⟨hx,h⟩
    rw [Finset.card_erase_of_mem hm, if_pos h]
    have hp : 0 < (U.filter (A.Adj v)).card := Finset.card_pos.mpr ⟨x,hm⟩
    omega
  · have hm : x ∉ U.filter (A.Adj v) := fun hm => h (Finset.mem_filter.mp hm).2
    rw [Finset.erase_eq_of_notMem hm, if_neg h, Nat.add_zero]

theorem degreeOn_erase_self (A : SimpleGraph X) (U : Finset X) (x : X)
    (hx : x ∈ U) :
    degreeOn A (U.erase x) x = degreeOn A U x := by
  have hself : ¬ A.Adj x x := A.irrefl
  simpa only [if_neg hself, Nat.add_zero] using (degreeOn_erase A U x x hx).symm

theorem degreeOn_eq_sum (A : SimpleGraph X) (U : Finset X) (v : X) :
    degreeOn A U v = ∑ y ∈ U, if A.Adj v y then 1 else 0 := by
  classical
  unfold degreeOn
  rw [← Finset.sum_filter]
  simp

theorem degree_sum_erase : degree_sum_erase_goal (X := X) := by
  classical
  intro A U x hx
  have hcount :
      (∑ y ∈ U.erase x, if A.Adj y x then 1 else 0) = degreeOn A U x := by
    calc
      _ = ∑ y ∈ U.erase x, if A.Adj x y then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        by_cases h : A.Adj y x
        · rw [if_pos h, if_pos h.symm]
        · have h' : ¬ A.Adj x y := fun hh => h hh.symm
          rw [if_neg h, if_neg h']
      _ = degreeOn A (U.erase x) x := (degreeOn_eq_sum A (U.erase x) x).symm
      _ = degreeOn A U x := degreeOn_erase_self A U x hx
  calc
    degreeSum A U = degreeOn A U x + ∑ y ∈ U.erase x, degreeOn A U y :=
      (Finset.add_sum_erase U (degreeOn A U) hx).symm
    _ = degreeOn A U x +
      ∑ y ∈ U.erase x, (degreeOn A (U.erase x) y + (if A.Adj y x then 1 else 0)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      exact degreeOn_erase A U x y hx
    _ = degreeSum A (U.erase x) + 2*degreeOn A U x := by
      rw [Finset.sum_add_distrib, hcount]
      unfold degreeSum
      simp [two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem dense_induced : dense_induced_goal (X := X) := by
  classical
  intro A U D hU hD hden
  suffices h : ∀ n : ℕ, ∀ T : Finset X, T.card = n →
      T.Nonempty → 2*D*T.card ≤ degreeSum A T →
      ∃ H : Finset X, H ⊆ T ∧ H.Nonempty ∧ ∀ x ∈ H, D ≤ degreeOn A H x by
    exact h U.card U rfl hU hden
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT hne hden
    by_cases hall : ∀ x ∈ T, D ≤ degreeOn A T x
    · exact ⟨T, Finset.Subset.refl T, hne, hall⟩
    · push_neg at hall
      obtain ⟨x,hx,hlo⟩ := hall
      let V := T.erase x
      have hcard : V.card + 1 = T.card := by
        dsimp [V]
        rw [Finset.card_erase_of_mem hx]
        have hp := Finset.card_pos.mpr hne
        omega
      have hlt : V.card < n := by omega
      have hsum : degreeSum A T = degreeSum A V + 2*degreeOn A T x :=
        degree_sum_erase (X := X) A T x hx
      have hexpand : 2*D*T.card = 2*D*V.card + 2*D := by
        rw [← hcard, Nat.mul_add, Nat.mul_one]
      have hden' : 2*D*V.card < degreeSum A V := by
        rw [hsum, hexpand] at hden
        omega
      have hV : V.Nonempty := by
        by_contra hn
        have he : V = ∅ := by
          by_contra hne'
          exact hn (Finset.nonempty_iff_ne_empty.mpr hne')
        simp [he, degreeSum] at hden'
      obtain ⟨H,hHV,hH,hmin⟩ := ih V.card hlt V rfl hV hden'.le
      exact ⟨H, hHV.trans (Finset.erase_subset _ _), hH, hmin⟩

theorem common_disjoint : common_disjoint_goal (X := X) := by
  classical
  intro A H P
  rw [Finset.disjoint_left]
  intro x hx hxc
  exact A.irrefl ((Finset.mem_filter.mp hxc).2 x hx)

#print axioms degreeOn_erase
#print axioms degreeOn_erase_self
#print axioms degreeOn_eq_sum
#print axioms degree_sum_erase
#print axioms dense_induced
#print axioms common_disjoint
end
end WildRamseyIndependentFeedbackSpec
