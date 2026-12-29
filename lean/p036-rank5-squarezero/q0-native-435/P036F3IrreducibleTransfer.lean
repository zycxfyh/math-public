import P036F3IrreducibleKernel
/- UNCOMPILED reusable common-kernel transfer. This is a single native
   theorem parameterized by a kernel-local annihilator, not another
   certificate representation; old row Q and zero-branch R retained. -/
namespace P036F3Irreducible
open P036F3PointwiseCert P036F3PointwiseSound
open P036F3PointwiseNil
universe u
variable {W:Type u}[AddCommGroup W][Module F W]
theorem lift_with_custom_kernel (r:Row)(hr:good r=true)(T A:E W)
    (hzero:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0)
    (hNil:A^4=0)(kp rem:P)
    (hK:∀{U:Type u}[AddCommGroup U][Module F U](Tk Ak:E U),
      ev (Tk+Ak) (Ppoly r.p0 r.p1)=0→
      ev (Tk-Ak) (Ppoly r.p0 r.p1)=0→
      ev Tk (Ppoly r.p0 r.p1)*(1-Tk*Tk)=0→Ak^4=0→
      ev ((Tk-Ak)*(Tk+Ak)) kp=0 ∧ ev ((Tk+Ak)*(Tk-Ak)) kp=0)
    (hR:eqP (mul kp r.Q) (mul r.R rem)=true):
    ev (T*T) (mul kp r.Q)=0 ∧
      ev ((T-A)*(T+A)) (mul kp r.Q)=0 ∧
      ev ((T+A)*(T-A)) (mul kp r.Q)=0:=by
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
  have hkA:Ak^4=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx:=LinearMap.congr_fun hNil (x:W)
    simpa [Ak,pow_succ',Module.End.mul_apply,Module.End.one_apply] using hx
  obtain ⟨hk1,hk2⟩ := hK Tk Ak hpp hmm hz hkA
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
  refine ⟨?_,?_,?_⟩
  · rw [ev_eqP _ hR,ev_mul,zero_branch_annihilator r hr T ht,zero_mul]
  · rw [ev_mul]
    exact annihilate_composition K _ _ hb1 kp r.Q hk1 (into_common Mp Mm _ pqm hmqm)
  · rw [ev_mul]
    exact annihilate_composition K _ _ hb2 kp r.Q hk2 (into_common Mp Mm _ pqp hmqp)

def rowL (p0 p1:F):P:=mul (Ksmall p0) (rowFor p0 p1).Q

theorem irreducible_rows (p0 p1:F)(hi:IsIrrRow p0 p1)(T A:E W)
    (hzero:ev T (Ppoly p0 p1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly p0 p1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly p0 p1)*(-A+1-(T-A)*(T-A))=0)
    (hNil:A^4=0):
    ev (T*T) (rowL p0 p1)=0 ∧ ev ((T-A)*(T+A)) (rowL p0 p1)=0 ∧
    ev ((T+A)*(T-A)) (rowL p0 p1)=0:=by
  let r:=rowFor p0 p1
  have hg:good r=true:=rowFor_good p0 p1
  have hI:r.p0=p0∧r.p1=p1:=rowFor_indices p0 p1
  have hrI:IsIrrRow r.p0 r.p1:=by simpa [hI.1,hI.2] using hi
  have hR:eqP (mul (Ksmall p0) r.Q)
    (mul r.R (if p0=1 then [1,1] else [1]))=true:=by
    rcases hi with ⟨h0,h1⟩|⟨h0,h1⟩
    · subst p0;subst p1;decide
    · rcases h1 with h|h <;> subst p0 <;> subst p1 <;> decide
  apply lift_with_custom_kernel r hg T A
    (by simpa [hI.1,hI.2] using hzero)
    (by simpa [hI.1,hI.2] using hplus)
    (by simpa [hI.1,hI.2] using hminus)
    hNil (Ksmall p0) (if p0=1 then [1,1] else [1]) _ hR
  intro U _ _ Tk Ak hp hm h0 hn
  simpa [hI.1] using irr_kernel_small r.p0 r.p1 hrI Tk Ak hp hm h0 hn

theorem recurrence_shape (p0 p1:F)(hi:IsIrrRow p0 p1):
    let l:=recurrenceCoeffs (rowL p0 p1)
    l.length=9 ∧ l.getD 8 0=1:=by
  rcases hi with ⟨h0,h1⟩|⟨h0,h1⟩
  · subst p0;subst p1;decide
  · rcases h1 with h|h <;> subst p0 <;> subst p1 <;> decide
end P036F3Irreducible
