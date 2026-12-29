import P036F3SplitUpper12Certificate
import P036F3SplitDimParamFilter
import P036F3ChosenAnnihilator
/- Static selected split upper12 for arbitrary S. Only the existing generic
   operator restriction lemma is used, never the finite-dimension wrapper. -/
noncomputable section
namespace P036F3SplitUpper12
open Module Q0Native P036F3PointwiseCert P036F3PointwiseSound P036F3Irreducible
open P036F3SplitFull P036F3SplitDimParam
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

theorem A3_cm2_zero (T A:Ew)(h4:A^4=0)
    (hz:ev T (Ppoly 2 0)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A))=0):
    A^3*(cm T A)^2=0:=by
  have hn:(-A)^4=0:=by
    calc (-A)^4=A^4:=by noncomm_ring
         _=0:=h4
  obtain ⟨h,_,_⟩:=original_rel T (-A) hn hz
    (by simpa [sub_eq_add_neg] using hm) (by simpa using hp)
  have hh:=A3_cp2_zero T (-A) h
  have hP:(-A)^3= -A^3:=by noncomm_ring
  have hC:cp T (-A)=cm T A:=by unfold cp cm;noncomm_ring
  rw [hP,hC,neg_mul] at hh
  exact neg_eq_zero.mp hh

theorem split_five_operators (T A:Ew)(h4:A^4=0)
    (hz:ev T (Ppoly 2 0)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A))=0):
    (m0 T)^5=0 ∧ (cp T A)^5=0 ∧ (cm T A)^5=0:=by
  obtain ⟨h,hT,hA⟩:=original_rel T A h4 hz hp hm
  have hP:=A3_cp2_zero T A h
  have hM:=A3_cm2_zero T A h4 hz hp hm
  let K:=splitKernel T A
  let Tk:=restricted K T hT
  let Ak:=restricted K A hA
  have hTc (x:K):((Tk x:K):W)=T x:=rfl
  have hAc (x:K):((Ak x:K):W)=A x:=rfl
  have hpc (x:K):(((Tk+Ak) x:K):W)=(T+A) x:=by
    simp [LinearMap.add_apply,hTc,hAc]
  have hmc (x:K):(((Tk-Ak) x:K):W)=(T-A) x:=by
    simp [LinearMap.sub_apply,hTc,hAc]
  have hpp:ev (Tk+Ak) (Ppoly 2 0)=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K (T+A) (Tk+Ak) hpc,eval_split_quad_all]
    exact x.property.1
  have hmm:ev (Tk-Ak) (Ppoly 2 0)=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [LinearMap.zero_apply,Submodule.coe_zero]
    rw [ev_restrict_compat K (T-A) (Tk-Ak) hmc,eval_split_quad_all]
    exact x.property.2
  obtain ⟨ha,hq⟩:=kernel_relations 2 0 Tk Ak hpp hmm
  have hAnti:Tk*Ak+Ak*Tk=0:=by simpa [sc] using ha
  have hSum:Tk*Tk+Ak*Ak=1:=by
    apply sub_eq_zero.mp
    simpa [sc,show (2:F)=-1 by decide,sub_eq_add_neg] using hq
  have hA4:Ak^4=0:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hh:=LinearMap.congr_fun h4 (x:W)
    simpa [Ak,pow_succ',Module.End.mul_apply,Module.End.one_apply] using hh
  obtain ⟨_,_,hCubeP,_,hCubeM,_,_,_,_,_⟩:=split_operator_powers Tk Ak hSum hAnti hA4
  let Cpk:Module.End F K:=(Tk-Ak)*(Tk+Ak)-1
  let Cmk:Module.End F K:=(Tk+Ak)*(Tk-Ak)-1
  have hpCompat(x:K):((Cpk x:K):W)=cp T A x:=by
    simp only [Cpk,cp,LinearMap.sub_apply,Submodule.coe_sub,Module.End.mul_apply,
      Module.End.one_apply,hmc,hpc,hTc,hAc,LinearMap.add_apply,Submodule.coe_add]
  have hmCompat(x:K):((Cmk x:K):W)=cm T A x:=by
    simp only [Cmk,cm,LinearMap.sub_apply,Submodule.coe_sub,Module.End.mul_apply,
      Module.End.one_apply,hpc,hmc,hTc,hAc,LinearMap.add_apply,Submodule.coe_add]
  have hpowP(n:Nat)(x:K):(((Cpk^n) x:K):W)= ((cp T A)^n) x:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hpCompat,ih]
  have hpowM(n:Nat)(x:K):(((Cmk^n) x:K):W)= ((cm T A)^n) x:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,hmCompat,ih]
  have hsideP:=into_common (mp T A) (mm T A) ((cp T A)^2) h.pcp h.mcp
  have hsideM:=into_common (mp T A) (mm T A) ((cm T A)^2) h.pcm h.mcm
  refine ⟨?_,?_,?_⟩
  · calc _=(m0 T)^2*(m0 T)^3:=by noncomm_ring
         _=0:=by rw [h.z0,zero_mul]
  · apply LinearMap.ext
    intro x
    let y:K:=⟨((cp T A)^2) x,hsideP x⟩
    have hAy:(Ak^3) y=0:=by
      apply Subtype.ext
      have hh:=LinearMap.congr_fun hP x
      simpa [Ak,y,pow_succ',Module.End.mul_apply,Module.End.one_apply] using hh
    rw [show (5:Nat)=3+2 by decide,pow_add,Module.End.mul_apply]
    change ((cp T A)^3) (y:W)=0
    rw [←hpowP 3 y]
    change ((((Cpk^3) y):K):W)=0
    change Cpk^3=Tk*Ak^3 at hCubeP
    rw [hCubeP,Module.End.mul_apply,hAy,map_zero,Submodule.coe_zero]
  · apply LinearMap.ext
    intro x
    let y:K:=⟨((cm T A)^2) x,hsideM x⟩
    have hAy:(Ak^3) y=0:=by
      apply Subtype.ext
      have hh:=LinearMap.congr_fun hM x
      simpa [Ak,y,pow_succ',Module.End.mul_apply,Module.End.one_apply] using hh
    rw [show (5:Nat)=3+2 by decide,pow_add,Module.End.mul_apply]
    change ((cm T A)^3) (y:W)=0
    rw [←hpowM 3 y]
    change ((((Cmk^3) y):K):W)=0
    change Cmk^3= -(Tk*Ak^3) at hCubeM
    rw [hCubeM,LinearMap.neg_apply,Module.End.mul_apply,hAy,map_zero,neg_zero,Submodule.coe_zero]

theorem split_twelve_operator_annihilator (T A:Ew)(h4:A^4=0)
    (hz:ev T (Ppoly 2 0)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A))=0):
    ev (T*T) (linPow 5)=0 ∧ ev ((T-A)*(T+A)) (linPow 5)=0 ∧
      ev ((T+A)*(T-A)) (linPow 5)=0:=by
  obtain ⟨h0,hP,hM⟩:=split_five_operators T A h4 hz hp hm
  rw [eval_linPow,eval_linPow,eval_linPow]
  exact ⟨h0,hP,hM⟩

variable {V:Type*}[AddCommGroup V][Module F V]
theorem original_selected_split_at_most_twelve
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    (h:Conditions m ω e n S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 12:=
  original_chosen_annihilator m ω e n S h 2 0 hRow hIdem (linPow 5) 12
    (by decide) (by decide) (by decide) split_twelve_operator_annihilator

#print axioms original_selected_split_at_most_twelve
end P036F3SplitUpper12
