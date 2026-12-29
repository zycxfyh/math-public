import RankFiveFieldOriginal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace IndependentFieldExtensionAudit
open RankFiveFieldPolynomial RankFiveAmbientRank
open MvPolynomial
open scoped Cardinal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Boundary field F5 is actually covered, not only infinite fields. -/
theorem boundary_five : (5:Cardinal)≤ #(ZMod 5) :=
  card_ge_five (K:=ZMod 5) (by decide) (by decide)

/-- Degree six is genuinely outside the degree<=cardinality principle:
a nonzero homogeneous polynomial vanishing at every F5 point. -/
def degreeSix : MvPolynomial (Fin 2) (ZMod 5) :=
  X 0 ^ 5 * X 1 - X 0 * X 1 ^5

theorem degreeSix_homogeneous : degreeSix.IsHomogeneous 6 := by
  exact ((isHomogeneous_X_pow (R:=ZMod 5) (0:Fin 2) 5).mul
      (isHomogeneous_X (ZMod 5) (1:Fin 2))).sub
    ((isHomogeneous_X (ZMod 5) (0:Fin 2)).mul
      (isHomogeneous_X_pow (R:=ZMod 5) (1:Fin 2) 5))

theorem degreeSix_vanishes (x:Fin 2→ZMod 5) : eval x degreeSix=0 := by
  simp [degreeSix,map_pow,ZMod.pow_card]

theorem degreeSix_nonzero : degreeSix≠0 := by
  let p:Fin 2→₀ℕ:=Finsupp.single 0 5+Finsupp.single 1 1
  let q:Fin 2→₀ℕ:=Finsupp.single 0 1+Finsupp.single 1 5
  have hp:p≠q := by
    intro h
    have hh:=congrArg (fun s:Fin 2→₀ℕ=>s 0) h
    norm_num [p,q,Finsupp.single_apply] at hh
  have hpoly:degreeSix=monomial p 1-monomial q 1 := by
    rw [degreeSix,X_pow_eq_monomial,X_pow_eq_monomial]
    simp only [MvPolynomial.X,monomial_mul_monomial,one_mul,mul_one,p,q]
  intro h
  have hh:=congrArg (fun r:MvPolynomial (Fin 2) (ZMod 5)=>r.coeff p) h
  rw [hpoly] at hh
  simp [coeff_monomial,hp,hp.symm] at hh

/-- Nonzero, ordinary one-dimensional F5 multiplication: a genuine
degree-two principal relation is transported to the actual closure. -/
theorem finite_rank_extension_control :
    RankAtMostFive
      (coordMul (mapCoeff (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)))
        (fun (_ _ _:Fin 1)=>(1:ZMod 5))))
      (coordWeight (mapWeight (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) (fun _:Fin 1=>1))) := by
  apply train_base_change _ _ _ (by decide) (by decide)
  refine ⟨1,by decide,fun _=> -1,?_⟩
  intro x
  funext i; fin_cases i
  simp [pp_succ,coordWeight,smul_eq_mul]
  change (∑ i:Fin 1,∑ j:Fin 1,(1:ZMod 5)*x i*x j) + -(x 0*x 0)=0
  simp [Fin.sum_univ_succ] <;> ring

#check RankFiveFieldOriginal.original_dim_three_after_algebraicClosure
#check RankFiveFieldPolynomial.train_base_change
#check RankFiveFieldStructural.structural_extension
#print axioms RankFiveFieldOriginal.original_dim_three_after_algebraicClosure
#print axioms RankFiveFieldPolynomial.train_base_change
#print axioms RankFiveFieldStructural.structural_extension
#print axioms boundary_five
#print axioms degreeSix_homogeneous
#print axioms degreeSix_vanishes
#print axioms degreeSix_nonzero
#print axioms finite_rank_extension_control
end IndependentFieldExtensionAudit
