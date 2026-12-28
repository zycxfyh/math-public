/- Native arbitrary-module to square-zero action representation.
   NOT kernel checked. This module does not assume a chosen complement,
   line coverage, scalar diagonal, or fixed radical dimension two.
   Formalizes the intrinsic radical space and its canonical block action.
   It does not yet prove the IMM criterion or all dimension exclusions. -/
import SplitThreeRingModule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
set_option autoImplicit false
namespace P029.AbstractRepresentation
open P029.SplitRing
variable {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]

/-- Any actual compatible split-ring module action gives its native
    algebra representation; no faithful assumption. -/
def originalAction [Module (R k) M] [IsScalarTower k (R k) M] :
    R k→ₐ[k] Module.End k M where
  toFun r:= {
    toFun:=fun x=>r • x
    map_add' x y:=smul_add r x y
    map_smul' a x:=by
      change r • (a • x)=a • (r • x)
      rw [← algebraMap_smul (R k) a x,← algebraMap_smul (R k) a (r • x),
        ← mul_smul,← mul_smul,mul_comm] }
  map_one':=by ext x; exact one_smul (R k) x
  map_mul' a b:=by ext x; exact mul_smul a b x
  map_zero':=by ext x; exact zero_smul (R k) x
  map_add' a b:=by ext x; exact add_smul a b x
  commutes' a:=by ext x; exact algebraMap_smul (R k) a x

theorem originalAction_eval [Module (R k) M] [IsScalarTower k (R k) M]
    (r:R k) (x:M) : originalAction r x=r • x := rfl

def RadOp (A:R k→ₐ[k] Module.End k M) (h:H k) : Module.End k M :=
  A (TrivSqZeroExt.inr h)

theorem radical_kills_radical (A:R k→ₐ[k] Module.End k M) (h h':H k) (x:M) :
    RadOp A h (RadOp A h' x)=0 := by
  have h0 : (TrivSqZeroExt.inr h:R k)*TrivSqZeroExt.inr h'=0:=by
    ext <;> simp
  have he:=A.map_mul (TrivSqZeroExt.inr h) (TrivSqZeroExt.inr h')
  rw [h0,map_zero] at he
  exact congrArg (fun f:Module.End k M=>f x) he.symm

/-- The whole radical image is the actual k-linear span of every image of
    every square-zero radical action. This definition is intrinsic. -/
def Radical (A:R k→ₐ[k] Module.End k M) : Submodule k M :=
  Submodule.span k {m | ∃ h:H k,∃ x:M,RadOp A h x=m}

theorem rad_mem (A:R k→ₐ[k] Module.End k M) (h:H k)(x:M) :
    RadOp A h x∈Radical A :=
  Submodule.subset_span ⟨h,x,rfl⟩

theorem radical_le_ker (A:R k→ₐ[k] Module.End k M)(h:H k) :
    Radical A≤LinearMap.ker (RadOp A h) := by
  apply Submodule.span_le.mpr
  rintro m ⟨h',x,rfl⟩
  exact LinearMap.mem_ker.mpr (radical_kills_radical A h h' x)

theorem radical_annihilated (A:R k→ₐ[k] Module.End k M)(h:H k)(w:Radical A) :
    RadOp A h w.val=0:=LinearMap.mem_ker.mp (radical_le_ker A h w.property)

theorem radical_action_add (A:R k→ₐ[k] Module.End k M)(h h':H k) :
    RadOp A (h+h')=RadOp A h+RadOp A h':=by
  unfold RadOp
  rw [TrivSqZeroExt.inr_add,map_add]

theorem radical_action_smul (A:R k→ₐ[k] Module.End k M)(a:k)(h:H k) :
    RadOp A (a • h)=a • RadOp A h:=by
  unfold RadOp
  rw [TrivSqZeroExt.inr_smul,map_smul]

def restrictedRadical (A:R k→ₐ[k] Module.End k M)(U:Submodule k M) :
    H k→ₗ[k] (U→ₗ[k] Radical A) where
  toFun h:=((RadOp A h).comp U.subtype).codRestrict (Radical A) (fun u=>rad_mem A h u.val)
  map_add' h h':=by
    ext u
    exact congrArg (fun f:Module.End k M=>f u.val) (radical_action_add A h h')
  map_smul' a h:=by
    ext u
    exact congrArg (fun f:Module.End k M=>f u.val) (radical_action_smul A a h)

def sumCoords (U W:Submodule k M) : (U×W)→ₗ[k] M :=
  U.subtype.coprod W.subtype

theorem sumCoords_bijective (U W:Submodule k M) (h:IsCompl U W) :
    Function.Bijective (sumCoords U W) := by
  constructor
  · intro x y he
    have hh : x.1.val+x.2.val=y.1.val+y.2.val:=he
    have hdiff : x.1.val-y.1.val=y.2.val-x.2.val:=by
      calc
        x.1.val-y.1.val=(x.1.val+x.2.val)-(y.1.val+x.2.val):=by abel
        _=(y.1.val+y.2.val)-(y.1.val+x.2.val):=congrArg (fun v:M=>v-(y.1.val+x.2.val)) hh
        _=y.2.val-x.2.val:=by abel
    have hU:x.1.val-y.1.val∈U:=U.sub_mem x.1.property y.1.property
    have hW:x.1.val-y.1.val∈W:=hdiff.symm ▸ W.sub_mem y.2.property x.2.property
    have hz:x.1.val-y.1.val∈U⊓W:=⟨hU,hW⟩
    rw [h.inf_eq_bot] at hz
    have hz0 : x.1.val-y.1.val=0:=by simpa using hz
    have hx:= sub_eq_zero.mp hz0
    refine Prod.ext (Subtype.ext hx) (Subtype.ext ?_)
    rw [hx] at hh
    exact add_left_cancel hh
  · intro m
    have hm:m∈U⊔W:=by rw [h.sup_eq_top]; trivial
    obtain ⟨u,hu,w,hw,he⟩:=Submodule.mem_sup.mp hm
    exact ⟨(⟨u,hu⟩,⟨w,hw⟩),he⟩

noncomputable def coordsEquiv (U W:Submodule k M) (h:IsCompl U W) :
    (U×W)≃ₗ[k] M:=LinearEquiv.ofBijective (sumCoords U W) (sumCoords_bijective U W h)

/-- Every actual scalar/radical action decomposes into its scalar part and
    the zero-square off-diagonal action in the chosen complement. -/
theorem abstract_action_formula (A:R k→ₐ[k] Module.End k M)
    (U:Submodule k M)(h:IsCompl U (Radical A)) (r:R k)(z:U×Radical A) :
    A r (coordsEquiv U (Radical A) h z)=
      coordsEquiv U (Radical A) h
        (r.fst • z.1,r.fst • z.2+restrictedRadical A U r.snd z.1) := by
  have hr:r=TrivSqZeroExt.inl r.fst+TrivSqZeroExt.inr r.snd:=by ext <;> simp
  have hinl:A (TrivSqZeroExt.inl r.fst)=algebraMap k (Module.End k M) r.fst:=A.commutes r.fst
  have hkill:=radical_annihilated A r.snd z.2
  change A r (z.1.val+z.2.val)=
    r.fst • z.1.val+(r.fst • z.2.val+RadOp A r.snd z.1.val)
  have hAr : A r=algebraMap k (Module.End k M) r.fst+RadOp A r.snd:=by
    calc
      A r=A (TrivSqZeroExt.inl r.fst+TrivSqZeroExt.inr r.snd):=congrArg A hr
      _=_:=by rw [map_add,hinl]; rfl
  rw [hAr,LinearMap.add_apply]
  simp only [map_add,hkill,add_zero]
  change r.fst • z.1.val+r.fst • z.2.val+RadOp A r.snd z.1.val=_
  abel

/-- A complement exists for any native vector space. For finite-dimensional
    M, both factors inherit finite-dimensional native instances. -/
theorem arbitrary_representation (A:R k→ₐ[k] Module.End k M):
    ∃ U:Submodule k M,∃ e:(U×Radical A)≃ₗ[k] M,
      (∀ z,e z=z.1.val+z.2.val) ∧
      ∀ r z,A r (e z)=e (r.fst • z.1,r.fst • z.2+restrictedRadical A U r.snd z.1) := by
  obtain ⟨U,hU⟩:=exists_isCompl (Radical A)
  refine ⟨U,coordsEquiv U (Radical A) hU.symm,fun _=>rfl,?_⟩
  exact abstract_action_formula A U hU.symm

/-- Faithful modules produce injective marked radical actions. Actual
    faithfulness is imposed on the original R-scalar action, not on a
    surrogate matrix model. -/
theorem faithful_radical_mark [Module (R k) M][IsScalarTower k (R k) M]
    [FaithfulSMul (R k) M] (U:Submodule k M)
    (h:IsCompl U (Radical (originalAction (k:=k) (M:=M)))) :
    Function.Injective (restrictedRadical (originalAction (k:=k) (M:=M)) U) := by
  intro a b he
  let A:=originalAction (k:=k) (M:=M)
  have hr:(TrivSqZeroExt.inr a:R k)=TrivSqZeroExt.inr b:=by
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=M)
    intro m
    obtain ⟨z,rfl⟩:=(coordsEquiv U (Radical A) h).surjective m
    change A (TrivSqZeroExt.inr a) (coordsEquiv U (Radical A) h z)=
      A (TrivSqZeroExt.inr b) (coordsEquiv U (Radical A) h z)
    rw [abstract_action_formula,abstract_action_formula]
    change coordsEquiv U (Radical A) h ((0:k) • z.1,(0:k) • z.2+restrictedRadical A U a z.1)=
      coordsEquiv U (Radical A) h ((0:k) • z.1,(0:k) • z.2+restrictedRadical A U b z.1)
    simp only [zero_smul,zero_add]
    change coordsEquiv U (Radical A) h (0,restrictedRadical A U a z.1)=
      coordsEquiv U (Radical A) h (0,restrictedRadical A U b z.1)
    exact congrArg (fun f : U→ₗ[k] Radical A=>coordsEquiv U (Radical A) h (0,f z.1)) he
  exact congrArg TrivSqZeroExt.snd hr

#print axioms originalAction_eval
#print axioms radical_annihilated
#print axioms abstract_action_formula
#print axioms arbitrary_representation
#print axioms faithful_radical_mark
end P029.AbstractRepresentation
