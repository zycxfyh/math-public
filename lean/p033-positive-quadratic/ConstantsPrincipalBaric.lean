import ConstantsPrincipalRank
import Mathlib.Algebra.MvPolynomial.Funext

/-! Candidate for the original normalized/homogeneous rank premise
in the optional constant and zero output class. -/
namespace PositiveQuadratic.ConstantsCandidate
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace RawSystem
variable (F : RawSystem (ι := ι))

def rationalConstant (i:ι) : ℚ := if i∈F.S.C then F.c i else 0

noncomputable def baricMul (x y:BaricSpace ι) : BaricSpace ι :=
  (x.1*y.1,fun i =>
    F.rationalConstant i*x.1*y.1+
    (∑ j∈F.S.L i,((F.l i j : ℚ)/2)*(x.1*y.2 j+y.1*x.2 j))+
    (∑ p∈F.S.Q i,((F.q i p : ℚ)/2)*(x.2 p.1*y.2 p.2+y.2 p.1*x.2 p.2)))

theorem baricMul_comm (x y:BaricSpace ι) : F.baricMul x y=F.baricMul y x := by
  apply Prod.ext
  · simp [baricMul,mul_comm]
  · funext i
    unfold baricMul
    simp only
    congr 1
    · congr 1
      · ring
      · apply Finset.sum_congr rfl;intro j hj;ring
    · apply Finset.sum_congr rfl;intro p hp;ring

theorem baricMul_add_left (x y z:BaricSpace ι) :
    F.baricMul (x+y) z=F.baricMul x z+F.baricMul y z := by
  apply Prod.ext
  · simp [baricMul,add_mul]
  · funext i
    simp only [baricMul,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    have hL : (∑ j ∈ F.S.L i, ((F.l i j:ℚ)/2)*((x.1+y.1)*z.2 j+z.1*(x.2 j+y.2 j))) =
        (∑ j ∈ F.S.L i, ((F.l i j:ℚ)/2)*(x.1*z.2 j+z.1*x.2 j))+
        (∑ j ∈ F.S.L i, ((F.l i j:ℚ)/2)*(y.1*z.2 j+z.1*y.2 j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj;ring
    have hQ : (∑ p ∈ F.S.Q i, ((F.q i p:ℚ)/2)*((x.2 p.1+y.2 p.1)*z.2 p.2+z.2 p.1*(x.2 p.2+y.2 p.2))) =
        (∑ p ∈ F.S.Q i, ((F.q i p:ℚ)/2)*(x.2 p.1*z.2 p.2+z.2 p.1*x.2 p.2))+
        (∑ p ∈ F.S.Q i, ((F.q i p:ℚ)/2)*(y.2 p.1*z.2 p.2+z.2 p.1*y.2 p.2)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp;ring
    rw [hL,hQ]
    ring

theorem baricMul_smul_left (a:ℚ) (x y:BaricSpace ι) :
    F.baricMul (a • x) y=a • F.baricMul x y := by
  apply Prod.ext
  · simp [baricMul,smul_eq_mul,mul_assoc]
  · funext i
    change F.rationalConstant i*(a*x.1)*y.1+
      (∑ j∈F.S.L i,((F.l i j : ℚ)/2)*((a*x.1)*y.2 j+y.1*(a*x.2 j)))+
      (∑ p∈F.S.Q i,((F.q i p : ℚ)/2)*((a*x.2 p.1)*y.2 p.2+y.2 p.1*(a*x.2 p.2))) =
      a*(F.rationalConstant i*x.1*y.1+
      (∑ j∈F.S.L i,((F.l i j : ℚ)/2)*(x.1*y.2 j+y.1*x.2 j))+
      (∑ p∈F.S.Q i,((F.q i p : ℚ)/2)*(x.2 p.1*y.2 p.2+y.2 p.1*x.2 p.2)))
    rw [mul_add,mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · congr 1
      · ring
      · apply Finset.sum_congr rfl;intro j hj;ring
    · apply Finset.sum_congr rfl;intro p hp;ring

theorem baricMul_smul_right (a:ℚ) (x y:BaricSpace ι) :
    F.baricMul x (a • y)=a • F.baricMul x y := by
  rw [baricMul_comm,baricMul_smul_left,baricMul_comm F y x]

noncomputable def principalAt (x:BaricSpace ι) : ℕ→BaricSpace ι
  | 0=>x
  | k+1=>F.baricMul (principalAt x k) x

noncomputable abbrev principal (u:ι→ℚ) (k:ℕ) := F.principalAt (1,u) k

noncomputable def principalRational (k:ℕ) (i:ι) : MvPolynomial ι ℚ :=
  MvPolynomial.map NNRat.coeHom (F.principalPoly k i)

noncomputable def plenaryRational (k:ℕ) (i:ι) : MvPolynomial ι ℚ :=
  MvPolynomial.map NNRat.coeHom (F.coordinates k i)

theorem principalRational_degree (k:ℕ) (i:ι) :
    (F.principalRational k i).totalDegree=(F.principalPoly k i).totalDegree := by
  simp [principalRational,MvPolynomial.totalDegree,
    support_map_of_injective _ System.nnrat_hom_injective]

theorem plenaryRational_degree (k:ℕ) (i:ι) :
    (F.plenaryRational k i).totalDegree=(F.coordinates k i).totalDegree := by
  simp [plenaryRational,MvPolynomial.totalDegree,
    support_map_of_injective _ System.nnrat_hom_injective]

theorem principal_eq_rational (u:ι→ℚ) (k:ℕ) :
    F.principal u k=(1,fun i=>eval u (F.principalRational k i)) := by
  induction k with
  | zero=>simp [principal,principalAt,principalRational,principalPoly]
  | succ k ih=>
    change F.baricMul (F.principal u k) (1,u)=_
    rw [ih]
    apply Prod.ext
    · simp [baricMul]
    · funext i
      simp only [baricMul,principalRational,principalPoly,principalStep,
        map_add,map_sum,map_mul,map_C,map_X,eval_C,eval_X]
      by_cases hi:i∈F.S.C <;> simp [constant,rationalConstant,NNRat.coeHom,hi] <;>
        (apply Finset.sum_congr rfl; intro j hj; rw [add_comm (u j)])

noncomputable def plenary (u:ι→ℚ) : ℕ→BaricSpace ι
  | 0=>(1,u)
  | k+1=>F.baricMul (plenary u k) (plenary u k)

theorem plenary_eq_rational (u:ι→ℚ) (k:ℕ) :
    F.plenary u k=(1,fun i=>eval u (F.plenaryRational k i)) := by
  induction k with
  | zero=>simp [plenary,plenaryRational,coordinates]
  | succ k ih=>
    rw [plenary,ih]
    apply Prod.ext
    · simp [baricMul]
    · funext i
      simp only [baricMul,plenaryRational,coordinates,step,
        map_add,map_sum,map_mul,map_C,map_X,eval_C,eval_X]
      by_cases hi:i∈F.S.C
      · simp [constant,rationalConstant,NNRat.coeHom,hi]
        congr 1
        · congr 1
          apply Finset.sum_congr rfl;intro j hj;ring
        · apply Finset.sum_congr rfl;intro p hp;ring
      · simp [constant,rationalConstant,NNRat.coeHom,hi]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

def PrincipalMonic (m:ℕ) (c:ℕ→ℚ) : Prop :=
  ∀ u:ι→ℚ,F.principal u m+∑ k∈Finset.range m,c k • F.principal u k=0

def PrincipalHomogeneous (m:ℕ) (c:ℕ→ℚ) : Prop :=
  ∀ x:BaricSpace ι,F.principalAt x m+
      ∑ k∈Finset.range m,(c k*x.1^(m-k)) • F.principalAt x k=0

theorem homogeneous_implies_normalized (m:ℕ) (c:ℕ→ℚ)
    (h:F.PrincipalHomogeneous m c) : F.PrincipalMonic m c := by
  intro u
  simpa [PrincipalHomogeneous,principal] using h (1,u)

theorem principal_shift (m:ℕ) (c:ℕ→ℚ) (h:F.PrincipalMonic m c)
    (a:ℕ) (u:ι→ℚ) :
    F.principal u (a+m)+∑ k∈Finset.range m,c k • F.principal u (a+k)=0 := by
  induction a with
  | zero=>simpa using h u
  | succ a ih=>
    let L:BaricSpace ι→ₗ[ℚ] BaricSpace ι :=
      { toFun:=fun z=>F.baricMul z (1,u)
        map_add':=fun x y=>F.baricMul_add_left x y (1,u)
        map_smul':=fun c x=>F.baricMul_smul_left c x (1,u) }
    have H:=congrArg L ih
    simp only [map_add,map_sum,map_smul,map_zero] at H
    change F.baricMul (F.principal u (a+m)) (1,u)+
        ∑ k∈Finset.range m,c k • F.baricMul (F.principal u (a+k)) (1,u)=0 at H
    simpa only [Nat.succ_add,principal,principalAt] using H

theorem principal_polynomial_shift (m:ℕ) (c:ℕ→ℚ) (h:F.PrincipalMonic m c)
    (a:ℕ) (i:ι) :
    F.principalRational (a+m) i+
      ∑ k∈Finset.range m,c k • F.principalRational (a+k) i=0 := by
  apply MvPolynomial.funext
  intro u
  let L:BaricSpace ι→ₗ[ℚ] ℚ :=
    { toFun:=fun z=>z.2 i
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  have hv (k:ℕ) : L (F.principal u k)=eval u (F.principalRational k i) := by
    rw [F.principal_eq_rational];rfl
  have H:=congrArg L (F.principal_shift m c h a u)
  simp only [map_add,map_sum,map_smul,map_zero,hv] at H
  simpa [Algebra.smul_def] using H

theorem principal_rank_degrees (m:ℕ) (hm:0<m) (c:ℕ→ℚ) (h:F.PrincipalMonic m c) :
    ∀ k i,(F.principalRational k i).totalDegree≤m := by
  classical
  let T := MvPolynomial.restrictTotalDegree ι ℚ m
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i
    by_cases hk:k<m
    · rw [F.principalRational_degree]
      exact (F.principal_degrees_le_succ k i).trans (by omega)
    · let a:=k-m
      have he:a+m=k:=Nat.sub_add_cancel (by omega)
      have hrel:=F.principal_polynomial_shift m c h a i
      rw [he] at hrel
      have hcoord:F.principalRational k i=
        -(∑ j∈Finset.range m,c j • F.principalRational (a+j) i) :=
        eq_neg_of_add_eq_zero_left hrel
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      change F.principalRational k i∈T
      rw [hcoord]
      apply T.neg_mem
      apply T.sum_mem
      intro j hj
      apply T.smul_mem
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      exact ih (a+j) (by have := Finset.mem_range.mp hj;omega) i

/-- The actual original homogeneous train premise, with human rank
m+1. All constants and zero outputs are permitted. -/
theorem original_rank_degree_bound (m:ℕ) (hm:0<m) (c:ℕ→ℚ)
    (h:F.PrincipalHomogeneous m c) :
    ∀ k i,(F.plenaryRational k i).totalDegree≤
      2^(min (Fintype.card ι-1) (m-1)) := by
  have hM (k:ℕ) (i:ι) : (F.principalPoly k i).totalDegree≤m := by
    rw [← F.principalRational_degree]
    exact F.principal_rank_degrees m hm c (F.homogeneous_implies_normalized m c h) k i
  intro k i
  rw [F.plenaryRational_degree]
  exact F.combined_bound_from_principal_polynomials m hM k i

end RawSystem
end PositiveQuadratic.ConstantsCandidate
