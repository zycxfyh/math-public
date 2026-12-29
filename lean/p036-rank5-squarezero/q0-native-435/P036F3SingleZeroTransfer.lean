import P036F3PointwiseNilLift
/- UNCOMPILED: new quotient-side factor removal with the existing native
   kernel restriction; no new certificate format or changes to old proofs. -/
namespace P036F3Irreducible
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseNil

section Side
variable {R:Type*}[Ring R][Algebra F R]
/-- Existing nilpotent intertwining permits removing an initial zero
    from Q, independently of the quadratic-row coefficients. -/
theorem dropped_side (r:Row)(hr:good r=true)(T A:R)(q:P)
    (hdrop:r.Q=0::q)(h4:A^4=0)
    (hz:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0):
    let M:=ev (T+A) (Ppoly r.p0 r.p1)
    M*A=ev (T+A) aPoly*M ∧ M*T=ev (T+A) f0poly*M ∧
      M*ev ((T-A)*(T+A)) q=0 ∧ M*ev ((T+A)*(T-A)) q=0:=by
  obtain ⟨ha,ht,hq0,hq1⟩:=pointwise_side r hr T A hz hp hm
  obtain ⟨hn0,hn1⟩:=nil_side_transport r T A h4 ha ht
  exact ⟨ha,ht,drop_zero_factor _ _ q hn0 (by rw [←hdrop];exact hq0),
    drop_zero_factor _ _ q hn1 (by rw [←hdrop];exact hq1)⟩
end Side

section Transfer
variable {W:Type*}[AddCommGroup W][Module F W]
/-- Keep the original already verified common-kernel polynomial K.
    Its composition with a shortened quotient polynomial is a new
    native consequence, not a changed value of the old good certificate. -/
theorem lift_dropped_old_kernel(r:Row)(hr:good r=true)(T A:E W)(q rem:P)
    (hdrop:r.Q=0::q)(h4:A^4=0)
    (hz:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0)
    (hdiv:eqP (mul r.K q) (mul r.R rem)=true):
    ev (T*T) (mul r.K q)=0 ∧ ev ((T-A)*(T+A)) (mul r.K q)=0 ∧
      ev ((T+A)*(T-A)) (mul r.K q)=0:=by
  let Mp:=ev (T+A) (Ppoly r.p0 r.p1)
  let Mm:=ev (T-A) (Ppoly r.p0 r.p1)
  let K:=LinearMap.ker Mp ⊓ LinearMap.ker Mm
  obtain ⟨hpA,hpT,hpQ0,hpQ1⟩:=dropped_side r hr T A q hdrop h4 hz hp hm
  have hneg:(-A)^4=0:=by
    calc (-A)^4=A^4:=by noncomm_ring
         _=0:=h4
  have hnplus:=hm
  have hnminus:=hp
  obtain ⟨hnA,hnT,hnQ0,hnQ1⟩:=dropped_side r hr T (-A) q hdrop hneg hz
    (by simpa [sub_eq_add_neg] using hnplus) (by simpa using hnminus)
  have hmA:Mm*A=(-ev (T-A) aPoly)*Mm:=by
    simpa [Mm,sub_eq_add_neg,mul_neg,neg_mul] using congrArg Neg.neg hnA
  have hmT:Mm*T=ev (T-A) f0poly*Mm:=by simpa [Mm,sub_eq_add_neg] using hnT
  have hmQ0:Mm*ev ((T-A)*(T+A)) q=0:=by simpa [Mm,sub_eq_add_neg] using hnQ1
  have hmQ1:Mm*ev ((T+A)*(T-A)) q=0:=by simpa [Mm,sub_eq_add_neg] using hnQ0
  let Tk:=restricted K T (stable_common Mp Mm T _ _ hpT hmT)
  let Ak:=restricted K A (stable_common Mp Mm A _ _ hpA hmA)
  have tp (x:K):((Tk x:K):W)=T x:=rfl
  have ap (x:K):((Ak x:K):W)=A x:=rfl
  have pp (x:K):(((Tk+Ak) x:K):W)=(T+A) x:=by simp [LinearMap.add_apply,tp,ap]
  have pm (x:K):(((Tk-Ak) x:K):W)=(T-A) x:=by simp [LinearMap.sub_apply,tp,ap]
  have hKp:ev (Tk+Ak) (Ppoly r.p0 r.p1)=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K (T+A) (Tk+Ak) pp]
    exact x.property.1
  have hKm:ev (Tk-Ak) (Ppoly r.p0 r.p1)=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K (T-A) (Tk-Ak) pm]
    exact x.property.2
  have hKz:ev Tk (Ppoly r.p0 r.p1)*(1-Tk*Tk)=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [Module.End.mul_apply,LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K T Tk tp]
    have he:((((1-Tk*Tk) x):K):W)=(1-T*T) x:=by
      simp [tp,LinearMap.sub_apply,Module.End.mul_apply]
    rw [he];exact LinearMap.congr_fun hz x
  obtain ⟨hKl,hKr⟩:=kernel_both r hr Tk Ak hKp hKm hKz
  have compat0 (x:K):((((Tk-Ak)*(Tk+Ak)) x:K):W)=((T-A)*(T+A)) x:=by
    simp only [Module.End.mul_apply,pp,pm]
  have compat1 (x:K):((((Tk+Ak)*(Tk-Ak)) x:K):W)=((T+A)*(T-A)) x:=by
    simp only [Module.End.mul_apply,pp,pm]
  have htz:ev T (tpoly r.p0 r.p1)=0:=by
    have hE:ev T [1,0,2]=1-T*T:=by
      simp [ev,show (2:F)=-1 by decide,sub_eq_add_neg] <;> noncomm_ring
    rw [tpoly,ev_mul,hE];exact hz
  refine ⟨?_,?_,?_⟩
  · rw [ev_eqP _ hdiv,ev_mul,zero_branch_annihilator r hr T htz,zero_mul]
  · rw [ev_mul]
    exact annihilate_composition K _ _ compat0 r.K q hKl (into_common Mp Mm _ hpQ0 hmQ0)
  · rw [ev_mul]
    exact annihilate_composition K _ _ compat1 r.K q hKr (into_common Mp Mm _ hpQ1 hmQ1)

def single_zeroL:P:=mul (rowFor 0 1).K ((rowFor 0 1).Q.drop 1)

theorem single_zero_row_annihilation (T A:E W)
    (h4:A^4=0)
    (hz:ev T (Ppoly 0 1)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 0 1)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 0 1)*(-A+1-(T-A)*(T-A))=0):
    ev (T*T) single_zeroL=0 ∧ ev ((T-A)*(T+A)) single_zeroL=0 ∧
      ev ((T+A)*(T-A)) single_zeroL=0:=
  lift_dropped_old_kernel (rowFor 0 1) (rowFor_good 0 1) T A
    ((rowFor 0 1).Q.drop 1) [1,1,1] (by decide) h4 hz hp hm (by decide)
end Transfer

end P036F3Irreducible