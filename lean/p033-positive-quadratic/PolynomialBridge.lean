import DegreeRecurrence
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Eval
namespace PositiveQuadratic
open MvPolynomial
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {R : Type v} [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]

/-- A coefficient semiring with no cancellation to zero. -/
def ZeroSumFree (R : Type v) [Add R] [Zero R] : Prop :=
  ∀ a b : R, a+b=0 → a=0 ∧ b=0

theorem degree_add_no_cancel (hz : ZeroSumFree R) (p q : MvPolynomial ι R) :
    (p+q).totalDegree = max p.totalDegree q.totalDegree := by
  classical
  have hs : (p+q).support = p.support ∪ q.support := by
    ext a
    simp only [Finset.mem_union,MvPolynomial.mem_support_iff,MvPolynomial.coeff_add]
    constructor
    · intro h
      by_contra! hn
      exact h (by simp [hn.1,hn.2])
    · intro h he
      exact h.elim (fun h => h (hz _ _ he).1) (fun h => h (hz _ _ he).2)
  rw [MvPolynomial.totalDegree,hs,Finset.sup_union]
  rfl

theorem degree_sum_no_cancel (hz : ZeroSumFree R) {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial ι R) :
    (∑ a ∈ s, f a).totalDegree = s.sup (fun a => (f a).totalDegree) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,degree_add_no_cancel hz,ih,Finset.sup_insert]

structure System (R : Type v) [CommSemiring R] where
  S : Support (ι := ι)
  l : ι → ι → R
  q : ι → ι × ι → R
  lne : ∀ i j, j ∈ S.L i → l i j ≠ 0
  qne : ∀ i p, p ∈ S.Q i → q i p ≠ 0

namespace System
variable (F : System (ι := ι) R)

noncomputable def polyStep (P : ι → MvPolynomial ι R) (i : ι) : MvPolynomial ι R :=
  (∑ j ∈ F.S.L i, C (F.l i j) * P j) +
  (∑ p ∈ F.S.Q i, C (F.q i p) * (P p.1 * P p.2))

noncomputable def coordinates (F : System (ι := ι) R) : ℕ → ι → MvPolynomial ι R
  | 0 => X
  | k+1 => F.polyStep (coordinates F k)

theorem totalDegree_polyStep (hz : ZeroSumFree R) (P : ι → MvPolynomial ι R)
    (hP : ∀ i, P i ≠ 0) (i : ι) :
    (F.polyStep P i).totalDegree = F.S.step (fun j => (P j).totalDegree) i := by
  unfold polyStep Support.step
  rw [degree_add_no_cancel hz,degree_sum_no_cancel hz,degree_sum_no_cancel hz]
  congr 1
  · apply Finset.sup_congr rfl
    intro j hj
    rw [totalDegree_mul_of_isDomain (by simpa using F.lne i j hj) (hP j),totalDegree_C,zero_add]
  · apply Finset.sup_congr rfl
    intro p hp
    rw [totalDegree_mul_of_isDomain (by simpa using F.qne i p hp) (mul_ne_zero (hP p.1) (hP p.2)),
      totalDegree_C,zero_add,totalDegree_mul_of_isDomain (hP p.1) (hP p.2)]

theorem totalDegree_coordinates (hz : ZeroSumFree R) (k : ℕ) (i : ι) :
    (F.coordinates k i).totalDegree = F.S.degrees k i := by
  induction k generalizing i with
  | zero => simp [coordinates,Support.degrees]
  | succ k ih =>
    have hP (j : ι) : F.coordinates k j ≠ 0 := by
      intro h
      have hh := ih j
      rw [h,totalDegree_zero] at hh
      have := F.S.degrees_positive k j
      omega
    rw [coordinates,totalDegree_polyStep F hz _ hP,Support.degrees]
    congr 1
    exact funext ih

/-- The coordinates are not an abstract degree recurrence: they are
    iterates under actual native MvPolynomial substitution. -/
theorem coordinates_subst (k : ℕ) (i : ι) :
    F.coordinates (k+1) i =
      eval₂Hom C (F.coordinates k) (F.coordinates 1 i) := by
  simp only [coordinates]
  unfold polyStep
  simp

theorem bounded_iterates_uniform (hz : ZeroSumFree R)
    (h : ∃ B : ℕ, ∀ k i, (F.coordinates k i).totalDegree ≤ B) :
    ∀ k i, (F.coordinates k i).totalDegree ≤ 2^(Fintype.card ι-1) := by
  obtain ⟨B,hB⟩ := h
  have hdeg : ∃ B : ℕ, ∀ k i, F.S.degrees k i ≤ B :=
    ⟨B,fun k i => (F.totalDegree_coordinates hz k i) ▸ hB k i⟩
  intro k i
  rw [F.totalDegree_coordinates hz]
  exact F.S.bounded_degree_sharp_upper hdeg k i

theorem bounded_iterates_iff_support_feasible (hz : ZeroSumFree R) :
    (∃ B : ℕ, ∀ k i, (F.coordinates k i).totalDegree ≤ B) ↔
      ∃ w : ι → ℕ, F.S.feasible w := by
  simp only [F.totalDegree_coordinates hz]
  exact F.S.bounded_iff_feasible

/-- An injective coefficient map preserves all exact degrees. Thus the
    theorem applies in fields to the image of a zero-sum-free coefficient
    semiring (for example nonnegative rationals inside Q). -/
theorem map_preserves_degree {K : Type*} [CommSemiring K] (f : R →+* K)
    (hf : Function.Injective f) (k : ℕ) (i : ι) :
    (MvPolynomial.map f (F.coordinates k i)).totalDegree =
      (F.coordinates k i).totalDegree := by
  simp only [MvPolynomial.totalDegree, support_map_of_injective _ hf]
#print axioms totalDegree_coordinates
#print axioms coordinates_subst
#print axioms bounded_iterates_uniform
#print axioms bounded_iterates_iff_support_feasible
#print axioms map_preserves_degree
end System
end PositiveQuadratic


