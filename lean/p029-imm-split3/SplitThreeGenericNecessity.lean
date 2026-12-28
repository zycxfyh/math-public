/- Generic native rank-space criterion, necessary direction.
   NOT kernel checked. Arbitrary k-vector spaces U and W, not constrained
   to dimension two. The underlying actual split-ring action is constructed
   directly using the official TrivSqZeroExt algebra API. -/
import SplitThreeAbstractRepresentation
import SplitThreeActualIMM
set_option autoImplicit false
namespace P029.GenericNecessity
open scoped Pointwise
open P029.SplitRing P029.ActualIMM
variable {k : Type*} [Field k]
variable {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

abbrev Marking (k X Y : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] := H k→ₗ[k] (X→ₗ[k] Y)

def offDiag (a:X→ₗ[k] Y):Module.End k (X×Y) where
  toFun z:=(0,a z.1)
  map_add' x y:=by simp
  map_smul' r x:=by simp

def radRep (rho:Marking k X Y):H k→ₗ[k] Module.End k (X×Y) where
  toFun h:=offDiag (rho h)
  map_add' x y:=by ext z <;> simp [offDiag]
  map_smul' r x:=by ext z <;> simp [offDiag]

theorem radSquare (rho:Marking k X Y)(h h':H k):radRep rho h*radRep rho h'=0:=by
  ext z <;> simp [radRep,offDiag]

def actionAlgGeneral (rho:Marking k X Y):R k→ₐ[k] Module.End k (X×Y):=
  TrivSqZeroExt.liftEquivOfComm ⟨radRep rho,radSquare rho⟩

abbrev nativeAction (rho:Marking k X Y):Module (R k) (X×Y):=
  Module.compHom (X×Y) (actionAlgGeneral rho).toRingHom

theorem generalAction (rho:Marking k X Y)(r:R k)(z:X×Y):
    letI:=nativeAction rho
    r • z=(r.fst • z.1,r.fst • z.2+rho r.snd z.1):=by
  change actionAlgGeneral rho r z=_
  rw [actionAlgGeneral,TrivSqZeroExt.liftEquivOfComm_apply,TrivSqZeroExt.lift_def]
  simp [Algebra.ofId_apply,radRep,offDiag]
  apply Prod.ext <;> simp

def rankOneY (rho:Marking k X Y)(phi:X→ₗ[k] k)(w:Y):
    letI:=nativeAction rho
    Module.End (R k) (X×Y):=by
  letI:=nativeAction rho
  exact {
    toFun:=fun z=>(0,phi z.1 • w)
    map_add':=by intro a b; simp [add_smul]
    map_smul':=by
      intro r z
      rw [generalAction,generalAction]
      simp [smul_smul,mul_comm] }

theorem image_line (rho:Marking k X Y)(phi:X→ₗ[k] k)(w:Y):
    letI:=nativeAction rho
    ∀ z∈LinearMap.range (rankOneY rho phi w),z.1=0 ∧ ∃ c:k,z.2=c • w:=by
  letI:=nativeAction rho
  rintro z ⟨x,rfl⟩
  exact ⟨rfl,phi x.1,rfl⟩

/-- Every nonzero realized W-line is forced by IMM: proper ideal
    multiplication gives the range of the explicit rank-one off-diagonal
    R-endomorphism. No assumption that radical action is onto W. -/
theorem original_IMM_line_coverage (rho:Marking k X Y)(phi:X→ₗ[k] k)
    (u:X)(hu:phi u=1):
    letI:=nativeAction rho
    IsIMM (R k) (X×Y)→
      ∀ w:Y,w≠0→∃ h:H k,(∃ x:X,rho h x=w)∧
        ∀ x:X,∃ c:k,rho h x=c • w:=by
  letI:=nativeAction rho
  intro hIMM w hw
  let F:=rankOneY rho phi w
  obtain ⟨I,hI⟩:=hIMM F
  have umem:(0,w)∈LinearMap.range F:=⟨(u,0),by
    change (0,phi u • w)=(0,w)
    rw [hu,one_smul]⟩
  have first_zero (r:R k)(hr:r∈I):r.fst=0:=by
    have ha:r • (u,(0:Y))∈I • (⊤:Submodule (R k) (X×Y)):=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rw [← hI] at ha
    have hz:((r • (u,(0:Y))).1)=0:=(image_line rho phi w _ ha).1
    rw [generalAction] at hz
    have he:=congrArg phi hz
    rw [map_smul,map_zero,hu,smul_eq_mul,mul_one] at he
    exact he
  have some_nonzero:∃ r:R k,r∈I ∧ ∃ z:X×Y,r • z≠0:=by
    by_contra h
    push_neg at h
    have hz:I • (⊤:Submodule (R k) (X×Y))≤⊥:=by
      apply Submodule.smul_le.mpr
      intro r hr z _
      simpa using h r hr z
    have hh:(0,w)∈I • (⊤:Submodule (R k) (X×Y)):=hI ▸ umem
    have he:(0,w)=(0:X×Y):=by simpa using hz hh
    exact hw (congrArg Prod.snd he)
  obtain ⟨r,hr,z,hz⟩:=some_nonzero
  have hform (x:X):r • (x,(0:Y))=(0,rho r.snd x):=by
    rw [generalAction,first_zero r hr]; simp
  have hall (x:X):∃ c:k,rho r.snd x=c • w:=by
    have hm:r • (x,(0:Y))∈I • (⊤:Submodule (R k) (X×Y)):=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rw [← hI,hform] at hm
    exact (image_line rho phi w _ hm).2
  obtain ⟨c,hc⟩:=hall z.1
  have hcn:c≠0:=by
    intro h0
    apply hz
    rw [generalAction,first_zero r hr,hc,h0]
    simp
  refine ⟨r.snd,⟨c⁻¹ • z.1,?_⟩,hall⟩
  rw [map_smul,hc,smul_smul,inv_mul_cancel₀ hcn,one_smul]

def rankOneX (rho:Marking k X Y)(phi:X→ₗ[k] k)(u:X)
    (hkill:∀ h:H k,rho h u=0):
    letI:=nativeAction rho
    Module.End (R k) (X×Y):=by
  letI:=nativeAction rho
  exact {
    toFun:=fun z=>(phi z.1 • u,0)
    map_add':=by intro a b; simp [add_smul]
    map_smul':=by
      intro r z
      rw [generalAction,generalAction]
      simp [smul_smul,mul_comm,hkill] }

/-- IMM forces trivial common radical kernel on the top complement.
    A nonzero common-kernel vector would be the image of a legitimate
    diagonal rank-one R-endomap, impossible as an ideal-multiple range. -/
theorem original_IMM_common_kernel (rho:Marking k X Y)
    (phi:X→ₗ[k] k)(u0:X)(hu0:phi u0=1)(w:Y)(hw:w≠0):
    letI:=nativeAction rho
    IsIMM (R k) (X×Y)→∀ u:X,(∀ h:H k,rho h u=0)→u=0:=by
  letI:=nativeAction rho
  intro hIMM u hk
  let F:=rankOneX rho phi u hk
  obtain ⟨I,hI⟩:=hIMM F
  have first_zero (r:R k)(hr:r∈I):r.fst=0:=by
    have hm:r • ((0:X),w)∈I • (⊤:Submodule (R k) (X×Y)):=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rw [← hI] at hm
    obtain ⟨z,hz⟩:=hm
    have he:=congrArg Prod.snd hz
    change (0:Y)=(r • ((0:X),w)).2 at he
    rw [generalAction] at he
    have hzero:r.fst • w=0:=by simpa using he.symm
    exact (smul_eq_zero.mp hzero).resolve_right hw
  let W:Submodule (R k) (X×Y):={
    carrier:={z|z.1=0}
    zero_mem':=rfl
    add_mem':=by intro a b ha hb; change a.1+b.1=0; rw [ha,hb,add_zero]
    smul_mem':=by intro r z hz; change (r • z).1=0; rw [generalAction,hz,smul_zero] }
  have hcontain:I • (⊤:Submodule (R k) (X×Y))≤W:=by
    apply Submodule.smul_le.mpr
    intro r hr z _
    change (r • z).1=0
    rw [generalAction,first_zero r hr,zero_smul]
  have hm:(u,(0:Y))∈LinearMap.range F:=⟨(u0,0),by
    change (phi u0 • u,0)=(u,0)
    rw [hu0,one_smul]⟩
  rw [hI] at hm
  exact hcontain hm

#print axioms generalAction
#print axioms original_IMM_line_coverage
#print axioms original_IMM_common_kernel
end P029.GenericNecessity
