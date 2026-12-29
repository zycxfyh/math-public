import RankFiveNil3
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

namespace RankFiveJordanChain
open RankFiveNil3
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

theorem nil_four_to_three [FiniteDimensional K W] (A:Module.End K W)
    (h:A^4=0) (hd:Module.finrank K W≤3) : A^3=0 := by
  ext x
  by_contra hn
  have h3:A (A (A x))≠0 := by simpa [pow_succ,Module.End.mul_apply] using hn
  have h4:A (A (A (A x)))=0 := by
    have hh:=congrArg (fun T:Module.End K W=>T x) h
    simpa [pow_succ,Module.End.mul_apply] using hh
  have h5:A (A (A (A (A x))))=0 := by rw [h4,map_zero]
  have h6:A (A (A (A (A (A x)))))=0 := by rw [h5,map_zero]
  let b:Fin 4→W:=![A (A (A x)),A (A x),A x,x]
  have hb:LinearIndependent K b := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have hh:g 0 • A (A (A x))+g 1 • A (A x)+g 2 • A x+g 3 • x=0 := by
      simpa [b,Fin.sum_univ_succ,add_assoc] using hg
    have hh3:=congrArg (fun v=>A (A (A v))) hh
    have hg3:g 3=0 := by
      have hp:g 3 • A (A (A x))=0 := by
        simpa [map_add,map_smul,h4,h5,h6] using hh3
      exact (smul_eq_zero.mp hp).resolve_right h3
    have hh2:=congrArg (fun v=>A (A v)) hh
    have hg2:g 2=0 := by
      have hp:g 2 • A (A (A x))=0 := by
        simpa [map_add,map_smul,hg3,h4,h5] using hh2
      exact (smul_eq_zero.mp hp).resolve_right h3
    have hh1:=congrArg A hh
    have hg1:g 1=0 := by
      have hp:g 1 • A (A (A x))=0 := by
        simpa [map_add,map_smul,hg3,hg2,h4] using hh1
      exact (smul_eq_zero.mp hp).resolve_right h3
    have hg0:g 0=0 := by
      have hp:g 0 • A (A (A x))=0 := by simpa [hg3,hg2,hg1] using hh
      exact (smul_eq_zero.mp hp).resolve_right h3
    intro i; fin_cases i <;> assumption
  have hh:=hb.fintype_card_le_finrank
  simp at hh
  omega

theorem nil_square_rank_le_one [FiniteDimensional K W] (A:Module.End K W)
    (h:A^2=0) (hd:Module.finrank K W≤3) :
    Module.finrank K (LinearMap.range A)≤1 := by
  have hk:LinearMap.range A≤LinearMap.ker A := by
    rintro w ⟨x,rfl⟩
    have hh:=congrArg (fun T:Module.End K W=>T x) h
    simpa [pow_succ,Module.End.mul_apply] using hh
  have hd' := Submodule.finrank_mono hk
  have hh:=A.finrank_range_add_finrank_ker
  omega

/-- If A³=0 but A²≠0, a native three-vector orbit is a whole basis
in dimension at most three. This is not Jordan-form black box. -/
theorem rank_two_basis [FiniteDimensional K W] (A:Module.End K W)
    (h:A^3=0) (hn:A^2≠0) (hd:Module.finrank K W≤3) :
    ∃b:Module.Basis (Fin 3) K W,LinearMap.toMatrixAlgEquiv b A=J := by
  have hx:∃x,A (A x)≠0 := by
    by_contra hh
    push_neg at hh
    apply hn
    ext x
    simpa [pow_succ,Module.End.mul_apply] using hh x
  obtain ⟨x,hx⟩:=hx
  have h3:A (A (A x))=0 := by
    have hh:=congrArg (fun T:Module.End K W=>T x) h
    simpa [pow_succ,Module.End.mul_apply] using hh
  have h4:A (A (A (A x)))=0 := by rw [h3,map_zero]
  let v:Fin 3→W:=![A (A x),A x,x]
  have hv:LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg
    have hh:g 0 • A (A x)+g 1 • A x+g 2 • x=0 := by
      simpa [v,Fin.sum_univ_succ,add_assoc] using hg
    have hh2:=congrArg (fun w=>A (A w)) hh
    have hg2:g 2=0 := by
      have hp:g 2 • A (A x)=0 := by simpa [map_add,map_smul,h3,h4] using hh2
      exact (smul_eq_zero.mp hp).resolve_right hx
    have hh1:=congrArg A hh
    have hg1:g 1=0 := by
      have hp:g 1 • A (A x)=0 := by simpa [map_add,map_smul,hg2,h3] using hh1
      exact (smul_eq_zero.mp hp).resolve_right hx
    have hg0:g 0=0 := by
      have hp:g 0 • A (A x)=0 := by simpa [hg1,hg2] using hh
      exact (smul_eq_zero.mp hp).resolve_right hx
    intro i; fin_cases i <;> assumption
  have hh:=hv.fintype_card_le_finrank
  have heq:Fintype.card (Fin 3)=Module.finrank K W := by simp at hh ⊢; omega
  let b:=basisOfLinearIndependentOfCardEqFinrank hv heq
  have hb:(b:Fin 3→W)=v:=coe_basisOfLinearIndependentOfCardEqFinrank hv heq
  refine ⟨b,?_⟩
  ext i j
  have hb0:b 0=A (A x):=by rw [show b 0=v 0 from congrFun hb 0]; rfl
  have hb1:b 1=A x:=by rw [show b 1=v 1 from congrFun hb 1]; rfl
  have hb2:b 2=x:=by rw [show b 2=v 2 from congrFun hb 2]; rfl
  rw [LinearMap.toMatrixAlgEquiv_apply]
  fin_cases j
  · change b.repr (A (b 0)) i=J (K:=K) i 0
    rw [hb0,h3]
    fin_cases i <;> simp [J]
  · change b.repr (A (b 1)) i=J (K:=K) i 1
    rw [hb1,←hb0]
    fin_cases i <;> simp [J]
  · change b.repr (A (b 2)) i=J (K:=K) i 2
    rw [hb2,←hb1]
    fin_cases i <;> simp [J]

#print axioms nil_four_to_three
#print axioms nil_square_rank_le_one
#print axioms rank_two_basis
end RankFiveJordanChain
