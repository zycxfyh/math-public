/- Actual arbitrary finite module with intrinsic radical dim2 has one of
   the already classified good matrix markings. Coordinates are an actual
   R-linear equivalence, not a count-only assumption. -/
import SplitThreeDimensionMiddle
import SplitThreeTwoTwoClassification
set_option autoImplicit false
namespace P029.MiddleCoordinates
open P029.SplitRing P029.NativeCriterion P029.GenericNecessity P029.OriginalBridge
open P029.AbstractRepresentation P029.DimensionExtremes P029.DimensionMiddle
open P029.FixedRingIso P029.ThreeTwoClassification
variable {k : Type*} [Field k] {X Y:Type*} [AddCommGroup X][Module k X]
  [AddCommGroup Y][Module k Y] {u : Nat}

def matrixMark (rho:Marking k X Y)
    (eX:X≃ₗ[k] U k u)(eY:Y≃ₗ[k] W k):Mark k u where
  toFun h:=LinearMap.toMatrix' (eY.toLinearMap.comp ((rho h).comp eX.symm.toLinearMap))
  map_add' a b:=by
    rw [map_add]
    rw [LinearMap.add_comp,LinearMap.comp_add,map_add]
  map_smul' a h:=by
    rw [map_smul]
    rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul]
    rfl

theorem matrixMark_apply (rho:Marking k X Y)(eX:X≃ₗ[k] U k u)(eY:Y≃ₗ[k] W k)
    (h:H k)(x:U k u):
    (matrixMark rho eX eY h).mulVec x=eY (rho h (eX.symm x)):=by
  change (LinearMap.toMatrix' (eY.toLinearMap.comp ((rho h).comp eX.symm.toLinearMap))).mulVec x=eY (rho h (eX.symm x))
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem coordinate_good (rho:Marking k X Y)(eX:X≃ₗ[k] U k u)(eY:Y≃ₗ[k] W k)
    (hi:Function.Injective rho)(hl:Covered rho)(hk:KernelZero rho):
    ∃ m:GoodMarks k u,m.val=matrixMark rho eX eY:=by
  let m:=matrixMark rho eX eY
  refine ⟨⟨m,?_,?_,?_⟩,rfl⟩
  · intro a b he
    apply hi
    ext x
    have hh:=congrArg (fun q:Rect k u=>q.mulVec (eX x)) he
    rw [matrixMark_apply,matrixMark_apply] at hh
    simpa using eY.injective hh
  · intro w hw
    have hn:eY.symm w≠0:=by intro he; apply hw; simpa using congrArg eY he
    obtain ⟨h,⟨x,hx⟩,hall⟩:=hl (eY.symm w) hn
    refine ⟨m h,⟨h,rfl⟩,⟨eX x,?_⟩,?_⟩
    · rw [matrixMark_apply,eX.symm_apply_apply,hx,eY.apply_symm_apply]
    · intro x
      obtain ⟨c,hc⟩:=hall (eX.symm x)
      refine ⟨c,?_⟩
      rw [matrixMark_apply,hc,map_smul,eY.apply_symm_apply]
  · intro x hx
    have h0 : eX.symm x=0:=by
      apply hk
      intro h
      have he:=hx (m h) ⟨h,rfl⟩
      rw [matrixMark_apply] at he
      apply eY.injective
      simpa using he
    simpa using congrArg eX h0

noncomputable def coordinatesRLinear (rho:Marking k X Y)
    (eX:X≃ₗ[k] U k u)(eY:Y≃ₗ[k] W k):
    letI:=nativeAction rho
    (X×Y)≃ₗ[R k] Rep (matrixMark rho eX eY):=by
  letI:=nativeAction rho
  let e:=eX.prodCongr eY
  exact {
    toEquiv:=e.toEquiv
    map_add':=e.map_add
    map_smul':=by
      intro r z
      change e (r • z)=actionAlg (matrixMark rho eX eY) r (e z)
      rw [generalAction,actionAlg_apply]
      change (eX (r.fst • z.1),eY (r.fst • z.2+rho r.snd z.1))=
        (r.fst • eX z.1,r.fst • eY z.2+(matrixMark rho eX eY r.snd).mulVec (eX z.1))
      rw [matrixMark_apply,eX.symm_apply_apply,map_smul,map_add,map_smul] }

variable {M:Type*}[AddCommGroup M][Module k M][Module (R k) M]
  [IsScalarTower k (R k) M][Module.Finite k M][FaithfulSMul (R k) M]

/-- This is the original arbitrary-object bridge for the two middle
    cases of the classification: actual IMM and faithful action, not
    encoded matrices as assumptions. -/
theorem actual_middle_class (hIMM:P029.ActualIMM.IsIMM (R k) M)
    (hw:Module.finrank k (W0 (k:=k) (M:=M))=2):
    (∃ m:GoodMarks k 2,Nonempty (Rep m.val≃ₗ[R k] M))∨
    (∃ m:GoodMarks k 3,Nonempty (Rep m.val≃ₗ[R k] M)):=by
  obtain ⟨U,hU,hi,hl,hK⟩:=actual_IMM_necessary hIMM
  let rho:=restrictedRadical (A (k:=k) (M:=M)) U
  have hd:=all_admissible_dimensions rho hi hK hl
  have hu:Module.finrank k U=2∨Module.finrank k U=3:=by
    rcases hd with ⟨hu,hy⟩|⟨hu,hy⟩|⟨hu,hy⟩|⟨hu,hy⟩
    · exact (by rw [hw] at hy; omega)
    · exact Or.inl hu
    · exact Or.inr hu
    · exact (by rw [hw] at hy; omega)
  let eY:= (Module.finBasisOfFinrankEq k (W0 (k:=k) (M:=M)) hw).equivFun
  let eR:=actualCoords U hU
  rcases hu with hu|hu
  · left
    let eX:U≃ₗ[k] P029.SplitRing.U k 2:=(Module.finBasisOfFinrankEq k U hu).equivFun
    obtain ⟨m,hm⟩:=coordinate_good rho eX eY hi hl hK
    refine ⟨m,?_⟩
    rw [hm]
    exact ⟨(coordinatesRLinear rho eX eY).symm.trans eR⟩
  · right
    let eX:U≃ₗ[k] P029.SplitRing.U k 3:=(Module.finBasisOfFinrankEq k U hu).equivFun
    obtain ⟨m,hm⟩:=coordinate_good rho eX eY hi hl hK
    refine ⟨m,?_⟩
    rw [hm]
    exact ⟨(coordinatesRLinear rho eX eY).symm.trans eR⟩

#print axioms coordinate_good
#print axioms coordinatesRLinear
#print axioms actual_middle_class
end P029.MiddleCoordinates
