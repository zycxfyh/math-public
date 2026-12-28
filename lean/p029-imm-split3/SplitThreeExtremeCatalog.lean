/- The two extreme dimension pairs have actual unique canonical modules.
   Both representatives are defined as honest native split-ring modules. -/
import SplitThreeMiddleCoordinates
set_option autoImplicit false
namespace P029.ExtremeCatalog
open scoped Pointwise
open P029.SplitRing P029.GenericNecessity P029.OriginalBridge P029.AbstractRepresentation
open P029.DimensionExtremes P029.DimensionMiddle P029.ActualIMM
variable {k : Type*} [Field k]

theorem regularIMM : IsIMM (R k) (R k):=by
  intro f
  refine ⟨Ideal.span {f 1},?_⟩
  rw [Submodule.ideal_span_singleton_smul]
  ext r
  rw [LinearMap.mem_range,Submodule.mem_smul_pointwise_iff_exists]
  have h (x:R k):f x=f 1*x:=by
    calc
      f x=f (x • (1:R k)):=by simp
      _=x • f 1:=map_smul f x 1
      _=_:=mul_comm _ _
  constructor
  · rintro ⟨x,hx⟩; exact ⟨x,Submodule.mem_top,(h x).symm.trans hx⟩
  · rintro ⟨x,_,hx⟩; exact ⟨x,(h x).trans hx⟩

abbrev DualTop (k : Type*) [Field k] := H k→ₗ[k] k

def dualMark : Marking k (DualTop k) k where
  toFun h := {
    toFun:=fun f=>f h
    map_add':=by intros; rfl
    map_smul':=by intros; rfl }
  map_add' a b:=by ext f; exact f.map_add a b
  map_smul' a b:=by ext f; exact f.map_smul a b

def DualRep (k:Type*)[Field k]:=DualTop k×k
instance dualAdd : AddCommGroup (DualRep k):=inferInstanceAs (AddCommGroup (DualTop k×k))
instance dualModule : Module (R k) (DualRep k):=nativeAction dualMark

theorem dual_action (r:R k)(z:DualRep k):
    r • z=(r.fst • z.1,r.fst*z.2+z.1 r.snd):=generalAction dualMark r z

variable {X Y:Type*}[AddCommGroup X][Module k X][Module.Finite k X]
  [AddCommGroup Y][Module k Y][Module.Finite k Y]

theorem extreme_regular (rho:Marking k X Y)(hi:Function.Injective rho)
    (hu:Module.finrank k X=1)(hw:Module.finrank k Y=3):
    letI:=nativeAction rho
    Nonempty ((R k)≃ₗ[R k] (X×Y)):=by
  letI:=nativeAction rho
  let eX:k≃ₗ[k] X:=LinearEquiv.ofFinrankEq _ _ (by simp [hu])
  let E:H k→ₗ[k] Y:=rho.flip (eX 1)
  have ih:Function.Injective E:=by
    intro a b he
    apply hi
    ext x
    obtain ⟨c,rfl⟩:=eX.surjective x
    have hx:eX c=c • eX 1:=by rw [← map_smul]; simp
    rw [hx,map_smul,map_smul]
    exact congrArg (fun y:Y=>c • y) he
  have hs:Function.Surjective E:=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [H,hw])).mp ih
  let eY:H k≃ₗ[k] Y:=LinearEquiv.ofBijective E ⟨ih,hs⟩
  have eY_apply (h:H k):eY h=rho h (eX 1):=rfl
  let e:(R k)≃(X×Y):={
    toFun:=fun r=>(eX r.fst,eY r.snd)
    invFun:=fun z=>⟨eX.symm z.1,eY.symm z.2⟩
    left_inv:=by intro r; apply TrivSqZeroExt.ext <;> simp
    right_inv:=by intro z; ext <;> simp }
  refine ⟨{toEquiv:=e,map_add':=?_,map_smul':=?_}⟩
  · intro a b
    change (eX (a.fst+b.fst),eY (a.snd+b.snd))=(eX a.fst+eX b.fst,eY a.snd+eY b.snd)
    simp
  · intro r s
    change (eX (r*s).fst,eY (r*s).snd)=r • ((eX s.fst,eY s.snd):X×Y)
    rw [generalAction]
    have he:eX s.fst=s.fst • eX 1:=by rw [← map_smul]; simp
    rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.snd_mul,op_smul_eq_smul]
    change (eX (r.fst*s.fst),eY (r.fst • s.snd+s.fst • r.snd))=
      (r.fst • eX s.fst,r.fst • eY s.snd+rho r.snd (eX s.fst))
    apply Prod.ext
    · change eX (r.fst*s.fst)=r.fst • eX s.fst
      exact eX.map_smul r.fst s.fst
    · change eY (r.fst • s.snd+s.fst • r.snd)=r.fst • eY s.snd+rho r.snd (eX s.fst)
      rw [map_add,map_smul,map_smul,he,map_smul,← eY_apply]

theorem extreme_dual (rho:Marking k X Y)(hk:KernelZero rho)
    (hu:Module.finrank k X=3)(hw:Module.finrank k Y=1):
    letI:=nativeAction rho
    Nonempty (DualRep k≃ₗ[R k] (X×Y)):=by
  letI:=nativeAction rho
  let eY:Y≃ₗ[k] k:=LinearEquiv.ofFinrankEq _ _ (by simp [hw])
  let L:X→ₗ[k] DualTop k:={
    toFun:=fun x=>eY.toLinearMap.comp (rho.flip x)
    map_add':=by intro x y; ext h; simp
    map_smul':=by intro a x; ext h; simp }
  have hi:Function.Injective L:=by
    intro x y he
    apply sub_eq_zero.mp
    apply hk
    intro h
    apply eY.injective
    have h0:=congrArg (fun f:DualTop k=>f h) he
    change eY (rho h x)=eY (rho h y) at h0
    rw [map_sub,map_sub,h0,sub_self,map_zero]
  have hs:Function.Surjective L:=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [DualTop,H,hu,Module.finrank_linearMap])).mp hi
  let eX:X≃ₗ[k] DualTop k:=LinearEquiv.ofBijective L ⟨hi,hs⟩
  let e:=eX.prodCongr eY
  have hact (h:H k)(x:X):eX x h=eY (rho h x):=rfl
  let iso:(X×Y)≃ₗ[R k] DualRep k:={
    toEquiv:=e.toEquiv
    map_add':=e.map_add
    map_smul':=by
      intro r z
      let z' : DualRep k := e z
      change e (r • z)= (r • z' : DualRep k)
      rw [generalAction,dual_action]
      change (eX (r.fst • z.1),eY (r.fst • z.2+rho r.snd z.1))=
        (r.fst • eX z.1,r.fst*eY z.2+eX z.1 r.snd)
      rw [hact,map_smul,map_add,map_smul,smul_eq_mul] }
  exact ⟨iso.symm⟩

variable {M:Type*}[AddCommGroup M][Module k M][Module (R k) M]
  [IsScalarTower k (R k) M][Module.Finite k M][FaithfulSMul (R k) M]

theorem actual_extreme_regular (hIMM:IsIMM (R k) M)
    (hw:Module.finrank k (W0 (k:=k) (M:=M))=3):
    Nonempty ((R k)≃ₗ[R k] M):=by
  obtain ⟨U,hU,hi,hl,hK⟩:=actual_IMM_necessary hIMM
  let rho:=restrictedRadical (A (k:=k) (M:=M)) U
  have hu:=radical_three_top_one rho hi hK hl hw
  obtain ⟨e⟩:=extreme_regular rho hi hu hw
  exact ⟨e.trans (actualCoords U hU)⟩

theorem actual_extreme_dual (hIMM:IsIMM (R k) M)
    (hw:Module.finrank k (W0 (k:=k) (M:=M))=1):
    Nonempty (DualRep k≃ₗ[R k] M):=by
  obtain ⟨U,hU,hi,hl,hK⟩:=actual_IMM_necessary hIMM
  let rho:=restrictedRadical (A (k:=k) (M:=M)) U
  have hu:=radical_one_top_three rho hi hK hw
  obtain ⟨e⟩:=extreme_dual rho hK hu hw
  exact ⟨e.trans (actualCoords U hU)⟩

#print axioms regularIMM
#print axioms actual_extreme_regular
#print axioms actual_extreme_dual
end P029.ExtremeCatalog
