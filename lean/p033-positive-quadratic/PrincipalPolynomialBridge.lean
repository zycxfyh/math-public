import PrincipalDegreeSupport
import OriginalTrainEquivalence

namespace PositiveQuadratic
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace System

variable (F : System (ι := ι) ℚ≥0)

/-- Both weights are one; keep the second input as the original X.
Coefficients are still in the nonnegative rationals. -/
noncomputable def principalPolyStep
    (P : ι → MvPolynomial ι ℚ≥0) (i : ι) : MvPolynomial ι ℚ≥0 :=
  (∑ j ∈ F.S.L i, C (F.l i j / 2) * (P j + X j)) +
  (∑ q ∈ F.S.Q i, C (F.q i q / 2) * (P q.1 * X q.2 + X q.1 * P q.2))

noncomputable def principalPoly : ℕ → ι → MvPolynomial ι ℚ≥0
  | 0 => X
  | k+1 => F.principalPolyStep (principalPoly k)

private theorem add_nonzero_of_left (p q : MvPolynomial ι ℚ≥0) (hp : p ≠ 0) :
    p+q ≠ 0 := by
  intro he
  apply hp
  ext a
  have h : p.coeff a = 0 := (nnrat_zero_sum_free _ _ (by
    simpa using congrArg (fun z : MvPolynomial ι ℚ≥0 => z.coeff a) he)).1
  simp [h]

/-- Exact degree recurrence, using the same no-cancellation lemma
as the previously verified plenary polynomial bridge. -/
theorem principalPolyStep_degree (P : ι → MvPolynomial ι ℚ≥0)
    (hP : ∀ j, 1 ≤ (P j).totalDegree) (i : ι) :
    (F.principalPolyStep P i).totalDegree =
      F.S.principalStep (fun j => (P j).totalDegree) i := by
  have hn (j : ι) : P j ≠ 0 := by
    intro h
    have hh := hP j
    rw [h,totalDegree_zero] at hh
    omega
  unfold principalPolyStep Support.principalStep
  rw [degree_add_no_cancel nnrat_zero_sum_free,
    degree_sum_no_cancel nnrat_zero_sum_free, degree_sum_no_cancel nnrat_zero_sum_free]
  congr 1
  · apply Finset.sup_congr rfl
    intro j hj
    rw [totalDegree_mul_of_isDomain
      (by simpa using div_ne_zero (F.lne i j hj) (by norm_num : (2:ℚ≥0)≠0))
      (add_nonzero_of_left _ _ (hn j)),
      totalDegree_C,zero_add,degree_add_no_cancel nnrat_zero_sum_free,totalDegree_X,
      max_eq_left (hP j)]
  · apply Finset.sup_congr rfl
    intro q hq
    rw [totalDegree_mul_of_isDomain
      (by simpa using div_ne_zero (F.qne i q hq) (by norm_num : (2:ℚ≥0)≠0))
      (add_nonzero_of_left _ _ (mul_ne_zero (hn q.1) (X_ne_zero q.2))),
      totalDegree_C,zero_add,degree_add_no_cancel nnrat_zero_sum_free,
      totalDegree_mul_of_isDomain (hn q.1) (X_ne_zero q.2),
      totalDegree_mul_of_isDomain (X_ne_zero q.1) (hn q.2),totalDegree_X,totalDegree_X]
    change max ((P q.1).totalDegree+1) (1+(P q.2).totalDegree) = 1+max (P q.1).totalDegree (P q.2).totalDegree
    omega

theorem principalPoly_degree (k : ℕ) (i : ι) :
    (F.principalPoly k i).totalDegree = F.S.principalDegrees k i := by
  induction k generalizing i with
  | zero => simp [principalPoly,Support.principalDegrees]
  | succ k ih =>
    rw [principalPoly,F.principalPolyStep_degree _ (fun j => (ih j).symm ▸
      F.S.principalDegrees_pos k j),Support.principalDegrees]
    congr 1
    exact funext ih

noncomputable def principalRational (k : ℕ) (i : ι) : MvPolynomial ι ℚ :=
  MvPolynomial.map NNRat.coeHom (F.principalPoly k i)

theorem principalRational_degree (k : ℕ) (i : ι) :
    (F.principalRational k i).totalDegree = F.S.principalDegrees k i := by
  simp only [principalRational,MvPolynomial.totalDegree,
    support_map_of_injective _ nnrat_hom_injective]
  exact F.principalPoly_degree k i

/-- Coordinate semantics: evaluate the polarized polynomials at the
same original u at every step, not at the preceding principal power. -/
theorem principal_eq_rational (u : ι → ℚ) (k : ℕ) :
    F.principal u k = (1,fun i => eval u (F.principalRational k i)) := by
  induction k with
  | zero => simp [principal,principalRational,principalPoly]
  | succ k ih =>
    rw [principal,ih]
    apply Prod.ext
    · simp [baricMul]
    · funext i
      simp only [baricMul,principalRational,principalPoly,principalPolyStep,
        map_add,map_sum,map_mul,map_C,map_X,eval_C,eval_X]
      simp [rational,mapSystem,NNRat.coeHom]
      apply Finset.sum_congr rfl
      intro j hj
      rw [add_comm (u j)]

/-- This normalized statement has human principal train degree m+1.
The full homogeneous weight-zero extension is a separate bridge. -/
def PrincipalMonicGeneral (m : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ u : ι → ℚ, F.principal u m +
    ∑ k ∈ Finset.range m, c k • F.principal u k = 0

theorem normalized_principal_shift (m : ℕ) (c : ℕ → ℚ)
    (h : F.PrincipalMonicGeneral m c) (a : ℕ) (u : ι → ℚ) :
    F.principal u (a+m) + ∑ k ∈ Finset.range m, c k • F.principal u (a+k) = 0 := by
  induction a with
  | zero => simpa using h u
  | succ a ih =>
    let L : BaricSpace ι →ₗ[ℚ] BaricSpace ι :=
      { toFun := fun z => F.baricMul z (1,u)
        map_add' := fun x y => F.baricMul_add_left x y (1,u)
        map_smul' := fun c x => F.baricMul_smul_left c x (1,u) }
    have H := congrArg L ih
    simp only [map_add,map_sum,map_smul,map_zero] at H
    change F.baricMul (F.principal u (a+m)) (1,u) +
      ∑ k ∈ Finset.range m, c k • F.baricMul (F.principal u (a+k)) (1,u) = 0 at H
    simpa only [Nat.succ_add,principal] using H

theorem principal_polynomial_shift (m : ℕ) (c : ℕ → ℚ)
    (h : F.PrincipalMonicGeneral m c) (a : ℕ) (i : ι) :
    F.principalRational (a+m) i +
      ∑ k ∈ Finset.range m, c k • F.principalRational (a+k) i = 0 := by
  apply MvPolynomial.funext
  intro u
  let L : BaricSpace ι →ₗ[ℚ] ℚ :=
    { toFun := fun z => z.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv (k : ℕ) : L (F.principal u k) = eval u (F.principalRational k i) := by
    rw [F.principal_eq_rational]; rfl
  have H := congrArg L (F.normalized_principal_shift m c h a u)
  simp only [map_add,map_sum,map_smul,map_zero,hv] at H
  simpa [Algebra.smul_def] using H

theorem principal_rank_degrees_le (m : ℕ) (hm : 0<m) (c : ℕ → ℚ)
    (h : F.PrincipalMonicGeneral m c) :
    ∀ k i, (F.principalRational k i).totalDegree ≤ m := by
  classical
  let T := MvPolynomial.restrictTotalDegree ι ℚ m
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i
    by_cases hk : k<m
    · rw [F.principalRational_degree]
      exact (F.S.principalDegrees_le_succ k i).trans (by omega)
    · let a := k-m
      have he : a+m=k := Nat.sub_add_cancel (by omega)
      have hrel := F.principal_polynomial_shift m c h a i
      rw [he] at hrel
      have hp : F.principalRational k i =
          -(∑ j ∈ Finset.range m, c j • F.principalRational (a+j) i) :=
        eq_neg_of_add_eq_zero_left hrel
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      change F.principalRational k i ∈ T
      rw [hp]
      apply T.neg_mem
      apply T.sum_mem
      intro j hj
      apply T.smul_mem
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      exact ih (a+j) (by have := Finset.mem_range.mp hj; omega) i

/-- Explicit rank-only bound, with m the zero-based terminal index.
Human rank is m+1, so m-1 is rank minus two. -/
theorem principal_rank_plenary_degree_bound (m : ℕ) (hm : 0<m)
    (c : ℕ → ℚ) (h : F.PrincipalMonicGeneral m c) :
    ∀ k i,(F.rational.coordinates k i).totalDegree ≤
      2^(min (Fintype.card ι-1) (m-1)) := by
  have hp : ∀ k i,F.S.principalDegrees k i ≤ m := by
    intro k i
    rw [← F.principalRational_degree]
    exact F.principal_rank_degrees_le m hm c h k i
  intro k i
  rw [F.rational_degree]
  exact F.S.plenary_degrees_rank_bound m hp k i

theorem principal_implies_plenary_normalized (m : ℕ) (hm : 0<m)
    (c : ℕ → ℚ) (h : F.PrincipalMonicGeneral m c) :
    ∃ m' : ℕ, 0<m' ∧ ∃ c' : ℕ → ℚ,F.PlenaryMonic m' c' :=
  F.monic_train_identity_of_bounded
    ⟨2^(min (Fintype.card ι-1) (m-1)),F.principal_rank_plenary_degree_bound m hm c h⟩

#print axioms principalPoly_degree
#print axioms principal_eq_rational
#print axioms principal_rank_plenary_degree_bound
#print axioms principal_implies_plenary_normalized
end System
end PositiveQuadratic
