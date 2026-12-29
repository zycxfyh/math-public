import P036F3PointwiseNilSide
/- New candidate: only two worst rows replaced; seven rows exact old 16. -/
namespace P036F3PointwiseNil
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseShort
variable {W:Type*}[AddCommGroup W][Module F W]
def worst (p0 p1:F):Prop:= (p0=2∧p1=0)∨(p0=1∧p1=2)
instance (p0 p1:F):Decidable (worst p0 p1):=by unfold worst;infer_instance
def rowL14(p0 p1:F):P:=
  if worst p0 p1 then
    mul (if p0=2 then (rowFor p0 p1).K else Kshort) ((rowFor p0 p1).Q.drop 1)
  else rowL16 p0 p1

theorem two_rows14(p0 p1:F)(hc:worst p0 p1)(T A:E W)(hNil:A^4=0)
    (hzero:ev T (Ppoly p0 p1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly p0 p1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly p0 p1)*(-A+1-(T-A)*(T-A))=0):
    ev (T*T) (rowL14 p0 p1)=0 ∧
    ev ((T-A)*(T+A)) (rowL14 p0 p1)=0 ∧
    ev ((T+A)*(T-A)) (rowL14 p0 p1)=0:=by
  let r:=rowFor p0 p1
  have hi:r.p0=p0 ∧ r.p1=p1:=rowFor_indices p0 p1
  have hr:good r=true:=rowFor_good p0 p1
  have hz0:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0:=by simpa [hi.1,hi.2] using hzero
  have hp0:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0:=by simpa [hi.1,hi.2] using hplus
  have hm0:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0:=by simpa [hi.1,hi.2] using hminus
  let Mp := ev (T+A) (Ppoly r.p0 r.p1)
  let Mm := ev (T-A) (Ppoly r.p0 r.p1)
  let K : Submodule F W := LinearMap.ker Mp ⊓ LinearMap.ker Mm
  obtain ⟨pa,pt,pqm,pqp⟩ := pointwise_side r hr T A hz0 hp0 hm0
  have hm' : ev (T+(-A)) (Ppoly r.p0 r.p1)*((-A)+1-(T+(-A))*(T+(-A)))=0 := by
    simpa [sub_eq_add_neg] using hm0
  have hp' : ev (T-(-A)) (Ppoly r.p0 r.p1)*(-(-A)+1-(T-(-A))*(T-(-A)))=0 := by
    simpa using hp0
  obtain ⟨ma,mt,mqp,mqm⟩ := pointwise_side r hr T (-A) hz0 hm' hp'
  have hma : Mm*A=(-ev (T-A) aPoly)*Mm := by
    have h := congrArg Neg.neg ma
    simpa [Mm,sub_eq_add_neg,mul_neg,neg_mul] using h
  have hmt : Mm*T=ev (T-A) f0poly*Mm := by simpa [Mm,sub_eq_add_neg] using mt
  have hmqp : Mm*ev ((T+A)*(T-A)) r.Q=0 := by simpa [Mm,sub_eq_add_neg] using mqp
  have hmqm : Mm*ev ((T-A)*(T+A)) r.Q=0 := by simpa [Mm,sub_eq_add_neg] using mqm
  obtain ⟨hnp1,hnp2⟩:=nil_side_transport r T A hNil pa pt
  have hNilNeg:(-A)^4=0:=by
    calc
      (-A)^4=A^4:=by noncomm_ring
      _=0:=hNil
  obtain ⟨hnm2,hnm1⟩:=nil_side_transport r T (-A) hNilNeg ma mt
  have hpQ:r.Q=0::(r.Q.drop 1):=by
    rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩ <;> subst p0 <;> subst p1 <;> decide
  let q:=r.Q.drop 1
  have hpq1:Mp*ev ((T-A)*(T+A)) q=0:=drop_zero_factor _ _ _ hnp1 (by rw [←hpQ];exact pqm)
  have hpq2:Mp*ev ((T+A)*(T-A)) q=0:=drop_zero_factor _ _ _ hnp2 (by rw [←hpQ];exact pqp)
  have hmq1:Mm*ev ((T-A)*(T+A)) q=0:=drop_zero_factor _ _ _
    (by simpa [Mm,sub_eq_add_neg] using hnm1) (by rw [←hpQ];exact hmqm)
  have hmq2:Mm*ev ((T+A)*(T-A)) q=0:=drop_zero_factor _ _ _
    (by simpa [Mm,sub_eq_add_neg] using hnm2) (by rw [←hpQ];exact hmqp)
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
    exact LinearMap.congr_fun hz0 x
  let kp:=if p0=2 then r.K else Kshort
  have hk:ev ((Tk-Ak)*(Tk+Ak)) kp=0 ∧ ev ((Tk+Ak)*(Tk-Ak)) kp=0:=by
    rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩
    · have h:kp=r.K:=by simp [kp,h0]
      rw [h]
      exact kernel_both r hr Tk Ak hpp hmm hz
    · have hn:(1:F)≠2:=by decide
      have h:kp=Kshort:=by simp [kp,h0,hn]
      rw [h]
      have hp0:r.p0=1:=hi.1.trans h0
      have hp1:r.p1=2:=hi.2.trans h1
      exact kernel_short_both r.p1 (Or.inr hp1) Tk Ak
        (by simpa [hp0] using hpp) (by simpa [hp0] using hmm) (by simpa [hp0] using hz)
  obtain ⟨hk1,hk2⟩:=hk
  have hb1 : ∀ x:K, ((((Tk-Ak)*(Tk+Ak)) x:K):W)=((T-A)*(T+A)) x := by
    intro x; simp only [Module.End.mul_apply,hmc,hpc]
  have hb2 : ∀ x:K, ((((Tk+Ak)*(Tk-Ak)) x:K):W)=((T+A)*(T-A)) x := by
    intro x; simp only [Module.End.mul_apply,hpc,hmc]
  have ht : ev T (tpoly r.p0 r.p1)=0 := by
    have h2 : (2:F)=-1 := by decide
    have hE : ev T [1,0,2]=1-T*T := by
      simp [ev,h2,sub_eq_add_neg] <;> noncomm_ring
    rw [tpoly,ev_mul,hE]
    exact hz0
  have hL:rowL14 p0 p1=mul kp q:=by simp [rowL14,hc,kp,q,r]
  have hdiv:eqP (mul kp q) (mul r.R (if p0=2 then r.K else Kshort))=true:=by
    rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩ <;> subst p0 <;> subst p1 <;> decide
  rw [hL]
  refine ⟨?_,?_,?_⟩
  · rw [ev_eqP _ hdiv,ev_mul,zero_branch_annihilator r hr T ht,zero_mul]
  · rw [ev_mul]
    exact annihilate_composition K _ _ hb1 kp q hk1 (into_common Mp Mm _ hpq1 hmq1)
  · rw [ev_mul]
    exact annihilate_composition K _ _ hb2 kp q hk2 (into_common Mp Mm _ hpq2 hmq2)

theorem all_rows14(p0 p1:F)(T A:E W)(hn:A^4=0)
    (hzero:ev T (Ppoly p0 p1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly p0 p1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly p0 p1)*(-A+1-(T-A)*(T-A))=0):
    ev (T*T) (rowL14 p0 p1)=0 ∧
    ev ((T-A)*(T+A)) (rowL14 p0 p1)=0 ∧
    ev ((T+A)*(T-A)) (rowL14 p0 p1)=0:=by
  by_cases hc:worst p0 p1
  · exact two_rows14 p0 p1 hc T A hn hzero hplus hminus
  · simpa [rowL14,hc] using all_rows16 p0 p1 T A hzero hplus hminus

theorem row_recurrence_shape14(p0 p1:F):
    let l:=recurrenceCoeffs (rowL14 p0 p1)
    0<l.length∧l.length≤15∧l.getD (l.length-1) 0=1:=by
  fin_cases p0 <;> fin_cases p1 <;> decide

#print axioms all_rows14
#print axioms row_recurrence_shape14
end P036F3PointwiseNil
