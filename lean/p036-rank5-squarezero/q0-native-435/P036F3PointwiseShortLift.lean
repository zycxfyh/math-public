import P036F3PointwiseShortKernel
import P036F3PointwiseSequence
/- UNCOMPILED. Exact reuse of verified quotient transport and restriction
   lemmas; only the two repeated-root kernel annihilators are replaced.
   Other seven checked L rows retain their original semantic proof. -/
namespace P036F3PointwiseShort
open P036F3PointwiseCert P036F3PointwiseSound
variable {W:Type*}[AddCommGroup W][Module F W]
theorem short_three_operators (r : Row) (hr : good r=true)
    (hp0:r.p0=1)(hp1:r.p1=1∨r.p1=2)(hR:r.R=Kshort) (T A : E W)
    (hzero : ev T (Ppoly r.p0 r.p1)*(1-T*T)=0)
    (hplus : ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0)
    (hminus : ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0) :
    ev (T*T) (mul Kshort r.Q)=0 ∧ ev ((T-A)*(T+A)) (mul Kshort r.Q)=0 ∧
      ev ((T+A)*(T-A)) (mul Kshort r.Q)=0 := by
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
  obtain ⟨hk1,hk2⟩ := kernel_short_both r.p1 hp1 Tk Ak
    (by simpa [hp0] using hpp) (by simpa [hp0] using hmm) (by simpa [hp0] using hz)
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
  · rw [ev_mul,←hR,zero_branch_annihilator r hr T ht,zero_mul]
  · rw [ev_mul]
    exact annihilate_composition K _ _ hb1 Kshort r.Q hk1 (into_common Mp Mm _ pqm hmqm)
  · rw [ev_mul]
    exact annihilate_composition K _ _ hb2 Kshort r.Q hk2 (into_common Mp Mm _ pqp hmqp)

def rowL16(p0 p1:F):P:=
  if p0=1 ∧ (p1=1∨p1=2) then mul Kshort (rowFor p0 p1).Q
  else (rowFor p0 p1).L

theorem row_R_short(p0 p1:F)(h0:p0=1)(h1:p1=1∨p1=2):
    (rowFor p0 p1).R=Kshort:=by
  subst p0
  rcases h1 with h|h <;> subst p1 <;> rfl

theorem all_rows16(p0 p1:F)(T A:E W)
    (hzero:ev T (Ppoly p0 p1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly p0 p1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly p0 p1)*(-A+1-(T-A)*(T-A))=0):
    ev (T*T) (rowL16 p0 p1)=0 ∧
    ev ((T-A)*(T+A)) (rowL16 p0 p1)=0 ∧
    ev ((T+A)*(T-A)) (rowL16 p0 p1)=0:=by
  let r:=rowFor p0 p1
  have hi:r.p0=p0 ∧ r.p1=p1:=rowFor_indices p0 p1
  have hg:good r=true:=rowFor_good p0 p1
  have h0:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0:=by simpa [hi.1,hi.2] using hzero
  have h1:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0:=by simpa [hi.1,hi.2] using hplus
  have h2:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0:=by simpa [hi.1,hi.2] using hminus
  by_cases h:p0=1 ∧ (p1=1∨p1=2)
  · have hp0:r.p0=1:=hi.1.trans h.1
    have hp1:r.p1=1∨r.p1=2:=by simpa [hi.2] using h.2
    have hR:r.R=Kshort:=row_R_short p0 p1 h.1 h.2
    simpa [rowL16,h,r] using short_three_operators r hg hp0 hp1 hR T A h0 h1 h2
  · simpa [rowL16,h,r] using all_three_operators r hg T A h0 h1 h2

theorem row_recurrence_shape16(p0 p1:F):
    let l:=recurrenceCoeffs (rowL16 p0 p1)
    0<l.length ∧ l.length≤17 ∧ l.getD (l.length-1) 0=1:=by
  fin_cases p0 <;> fin_cases p1 <;> decide

end P036F3PointwiseShort
