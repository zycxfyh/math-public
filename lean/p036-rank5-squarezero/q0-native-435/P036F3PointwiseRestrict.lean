import P036F3PointwiseKernel
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic

/- UNCOMPILED. Restrict exactly once to ker(P(T+A)) ∩ ker(P(T−A));
   there is no quotient construction. Actual F1 equations at 0,+1,−1. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert
variable {W : Type*} [AddCommGroup W] [Module F W]
abbrev E (W : Type*) [AddCommGroup W] [Module F W] := Module.End F W

def restricted (K : Submodule F W) (D : E W)
    (h : ∀ x ∈ K, D x ∈ K) : E K where
  toFun x := ⟨D x, h x x.property⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' a x := by apply Subtype.ext; simp

@[simp] theorem restricted_apply (K : Submodule F W) (D : E W) (h) (x : K) :
    ((restricted K D h x : K) : W)=D x := rfl

theorem scalar_apply_compat (K : Submodule F W) (a : F) (x : K) :
    (((sc a : E K) x : K) : W)=(sc a : E W) x := by
  simp [sc, Algebra.algebraMap_eq_smul_one]

-- For an arbitrary polynomial evaluation, restriction/subtype transport
-- respects every scalar coefficient, not merely the checked table entries.
theorem ev_restrict_compat (K : Submodule F W) (B : E W) (Bk : E K)
    (h : ∀ x : K, ((Bk x : K) : W)=B x) (p : P) (x : K) :
    (((ev Bk p) x : K) : W)=(ev B p) x := by
  induction p generalizing x with
  | nil => simp [ev]
  | cons a as ih =>
    simp only [ev, LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add]
    rw [scalar_apply_compat, h, ih]

theorem stable_common (Mp Mm D U V : E W)
    (hp : Mp*D=U*Mp) (hm : Mm*D=V*Mm) :
    ∀ x ∈ LinearMap.ker Mp ⊓ LinearMap.ker Mm,
      D x ∈ LinearMap.ker Mp ⊓ LinearMap.ker Mm := by
  intro x hx
  have hpx : Mp x=0 := hx.1
  have hmx : Mm x=0 := hx.2
  constructor
  · change Mp (D x)=0
    simpa [Module.End.mul_apply,hpx] using LinearMap.congr_fun hp x
  · change Mm (D x)=0
    simpa [Module.End.mul_apply,hmx] using LinearMap.congr_fun hm x

theorem into_common (Mp Mm Q : E W) (hp : Mp*Q=0) (hm : Mm*Q=0) :
    ∀ x : W, Q x ∈ LinearMap.ker Mp ⊓ LinearMap.ker Mm := by
  intro x
  constructor
  · simpa [Module.End.mul_apply] using LinearMap.congr_fun hp x
  · simpa [Module.End.mul_apply] using LinearMap.congr_fun hm x

theorem annihilate_composition (K : Submodule F W) (B : E W) (Bk : E K)
    (h : ∀ x : K, ((Bk x : K) : W)=B x)
    (p q : P) (hp : ev Bk p = 0)
    (hq : ∀ x : W, ev B q x ∈ K) :
    ev B p * ev B q=0 := by
  apply LinearMap.ext
  intro x
  let y : K := ⟨ev B q x, hq x⟩
  have hy : ev Bk p y=0 := by rw [hp]; rfl
  have hval := congrArg (fun z:K => (z:W)) hy
  rw [ev_restrict_compat K B Bk h p y] at hval
  simpa [y,Module.End.mul_apply] using hval

-- Exact operator form wanted by the affine two-step argument.
theorem all_three_operators (r : Row) (hr : good r=true) (T A : E W)
    (hzero : ev T (Ppoly r.p0 r.p1)*(1-T*T)=0)
    (hplus : ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0)
    (hminus : ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0) :
    ev (T*T) r.L=0 ∧ ev ((T-A)*(T+A)) r.L=0 ∧
      ev ((T+A)*(T-A)) r.L=0 := by
  let Mp := ev (T+A) (Ppoly r.p0 r.p1)
  let Mm := ev (T-A) (Ppoly r.p0 r.p1)
  let K : Submodule F W := LinearMap.ker Mp ⊓ LinearMap.ker Mm
  obtain ⟨pa,pt,pqm,pqp⟩ := pointwise_side r hr T A hzero hplus hminus
  have hm' : ev (T+(-A)) (Ppoly r.p0 r.p1)*((-A)+1-(T+(-A))*(T+(-A)))=0 := by
    simpa [sub_eq_add_neg] using hminus
  have hp' : ev (T-(-A)) (Ppoly r.p0 r.p1)*(-(-A)+1-(T-(-A))*(T-(-A)))=0 := by
    simpa using hplus
  obtain ⟨ma,mt,mqp,mqm⟩ := pointwise_side r hr T (-A) hzero hm' hp'
  have hma : Mm*A=(-ev (T-A) aPoly)*Mm := by
    have h := congrArg Neg.neg ma
    simpa [Mm,sub_eq_add_neg,mul_neg,neg_mul] using h
  have hmt : Mm*T=ev (T-A) f0poly*Mm := by simpa [Mm,sub_eq_add_neg] using mt
  have hmqp : Mm*ev ((T+A)*(T-A)) r.Q=0 := by simpa [Mm,sub_eq_add_neg] using mqp
  have hmqm : Mm*ev ((T-A)*(T+A)) r.Q=0 := by simpa [Mm,sub_eq_add_neg] using mqm
  have hA : ∀ x∈K, A x∈K := stable_common Mp Mm A _ _ pa hma
  have hT : ∀ x∈K, T x∈K := stable_common Mp Mm T _ _ pt hmt
  let Tk := restricted K T hT
  let Ak := restricted K A hA
  have hTc : ∀ x:K, ((Tk x:K):W)=T x := fun x => rfl
  have hpc : ∀ x:K, (((Tk+Ak) x:K):W)=(T+A) x := by
    intro x; simp [Tk,Ak,LinearMap.add_apply]
  have hmc : ∀ x:K, (((Tk-Ak) x:K):W)=(T-A) x := by
    intro x; simp [Tk,Ak,LinearMap.sub_apply]
  have hpp : ev (Tk+Ak) (Ppoly r.p0 r.p1)=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K (T+A) (Tk+Ak) hpc]
    exact x.property.1
  have hmm : ev (Tk-Ak) (Ppoly r.p0 r.p1)=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K (T-A) (Tk-Ak) hmc]
    exact x.property.2
  have hz : ev Tk (Ppoly r.p0 r.p1)*(1-Tk*Tk)=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [Module.End.mul_apply,LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K T Tk hTc]
    have he : ((((1-Tk*Tk) x):K):W)=(1-T*T) x := by
      simp [Tk,LinearMap.sub_apply,Module.End.mul_apply]
    rw [he]
    exact LinearMap.congr_fun hzero x
  obtain ⟨hk1,hk2⟩ := kernel_both r hr Tk Ak hpp hmm hz
  have hb1 : ∀ x:K, ((((Tk-Ak)*(Tk+Ak)) x:K):W)=((T-A)*(T+A)) x := by
    intro x; simp only [Module.End.mul_apply,hmc,hpc]
  have hb2 : ∀ x:K, ((((Tk+Ak)*(Tk-Ak)) x:K):W)=((T+A)*(T-A)) x := by
    intro x; simp only [Module.End.mul_apply,hpc,hmc]
  have ht : ev T (tpoly r.p0 r.p1)=0 := by
    have h2 : (2:F)=-1 := by decide
    have hE : ev T [1,0,2]=1-T*T := by
      simp [ev,h2,sub_eq_add_neg] <;> noncomm_ring
    rw [tpoly,ev_mul,hE]
    exact hzero
  refine ⟨final_zero_branch r hr _ (zero_branch_annihilator r hr T ht), ?_, ?_⟩
  · apply final_product r hr
    exact annihilate_composition K _ _ hb1 r.K r.Q hk1 (into_common Mp Mm _ pqm hmqm)
  · apply final_product r hr
    exact annihilate_composition K _ _ hb2 r.K r.Q hk2 (into_common Mp Mm _ pqp hmqp)

end P036F3PointwiseSound
