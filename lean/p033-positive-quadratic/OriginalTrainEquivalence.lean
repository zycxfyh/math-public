import PrincipalRank
import Mathlib.Algebra.MvPolynomial.Funext
namespace PositiveQuadratic
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace System
variable (F : System (ι := ι) ℚ≥0)

theorem plenary_shift (u : ι → ℚ) (a k : ℕ) :
    F.plenary u (a+k) = F.plenary (F.plenary u a).2 k := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    change F.plenary u a = (1,(F.plenary u a).2)
    rw [F.plenary_eq_coordinates]
  | succ k ih =>
    rw [Nat.add_succ]; change F.baricMul (F.plenary u (a+k)) (F.plenary u (a+k)) = F.baricMul (F.plenary (F.plenary u a).2 k) (F.plenary (F.plenary u a).2 k); rw [ih]

def PlenaryMonic (m : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ u : ι → ℚ, F.plenary u m + ∑ k ∈ Finset.range m, c k • F.plenary u k = 0

theorem polynomial_relation_shift (m : ℕ) (c : ℕ → ℚ)
    (h : F.PlenaryMonic m c) (a : ℕ) (i : ι) :
    F.rational.coordinates (a+m) i +
      ∑ k ∈ Finset.range m, c k • F.rational.coordinates (a+k) i = 0 := by
  apply MvPolynomial.funext
  intro u
  let L : BaricSpace ι →ₗ[ℚ] ℚ :=
    { toFun := fun z => z.2 i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hv (k : ℕ) : L (F.plenary u k) = eval u (F.rational.coordinates k i) := by
    rw [F.plenary_eq_coordinates]; rfl
  have hs : F.plenary u (a+m) + ∑ k ∈ Finset.range m, c k • F.plenary u (a+k) = 0 := by
    simp only [F.plenary_shift]
    exact h _
  have hh := congrArg L hs
  simp only [map_add,map_sum,map_smul,map_zero,hv] at hh
  simpa [Algebra.smul_def] using hh

theorem bounded_of_monic_train_identity (m : ℕ) (hm : 0 < m) (c : ℕ → ℚ)
    (h : F.PlenaryMonic m c) :
    ∃ B : ℕ, ∀ k i, (F.rational.coordinates k i).totalDegree ≤ B := by
  classical
  let B := (Finset.range m).sup (fun k => Finset.univ.sup (fun i : ι => (F.rational.coordinates k i).totalDegree))
  let T := MvPolynomial.restrictTotalDegree ι ℚ B
  have hb : ∀ k < m, ∀ i : ι, (F.rational.coordinates k i).totalDegree ≤ B := by
    intro k hk i
    exact (Finset.le_sup (f := fun i : ι => (F.rational.coordinates k i).totalDegree) (Finset.mem_univ i)).trans (Finset.le_sup (f := fun k => Finset.univ.sup (fun i : ι => (F.rational.coordinates k i).totalDegree)) (Finset.mem_range.mpr hk))
  refine ⟨B,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k<m
    · exact hb k hk
    · intro i
      let a := k-m
      have he : a+m=k := Nat.sub_add_cancel (by omega)
      have hrel := F.polynomial_relation_shift m c h a i
      rw [he] at hrel
      have hcoord : F.rational.coordinates k i =
          -(∑ j ∈ Finset.range m, c j • F.rational.coordinates (a+j) i) :=
        eq_neg_of_add_eq_zero_left hrel
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      change F.rational.coordinates k i ∈ T
      rw [hcoord]
      apply T.neg_mem
      apply T.sum_mem
      intro j hj
      apply T.smul_mem
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      exact ih (a+j) (by have := Finset.mem_range.mp hj; omega) i

theorem monic_train_iff_noQuadraticCycle :
    (∃ m : ℕ, 0<m ∧ ∃ c : ℕ → ℚ, F.PlenaryMonic m c) ↔ F.S.noQuadraticCycle := by
  constructor
  · rintro ⟨m,hm,c,h⟩
    exact F.rational_bounded_iff_noQuadraticCycle.mp (F.bounded_of_monic_train_identity m hm c h)
  · exact F.monic_train_identity_of_noQuadraticCycle

theorem monic_train_sharp_degree_bound
    (h : ∃ m : ℕ, 0<m ∧ ∃ c : ℕ → ℚ, F.PlenaryMonic m c) :
    ∀ k i, (F.rational.coordinates k i).totalDegree ≤ 2^(Fintype.card ι-1) :=
  F.rational_bounded_degree (F.rational_bounded_iff_noQuadraticCycle.mpr (F.monic_train_iff_noQuadraticCycle.mp h))
#print axioms plenary_shift
#print axioms polynomial_relation_shift
#print axioms bounded_of_monic_train_identity
#print axioms monic_train_iff_noQuadraticCycle
#print axioms monic_train_sharp_degree_bound
end System
end PositiveQuadratic


