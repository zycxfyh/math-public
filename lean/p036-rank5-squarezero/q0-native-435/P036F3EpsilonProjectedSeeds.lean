import P036F3EpsilonProjection
import P10NativeGuardGeneration
/- UNCOMPILED. Projected repeated-epsilon source elimination.
   All actual monogenicity is supplied by the native Generated predicate.
   The projector P is not assumed surjective. -/
noncomputable section
namespace P036F3Epsilon
open P036F3PointwiseCert P036F3PointwiseSound
open P036F3PointwiseOriginal P10NativeFormalCancellation
open scoped BigOperators

variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

def epsSource (T A:Ew) (v w:W) (u:F):W:=
  let D:=T+u • A
  ev D (Ppoly 1 1) ((2:F) • D v-v+u • D w)

def epsSeedV (T A:Ew) (v w:W):W:=(2:F) • T v-v+T w+(2:F) • A v+A w

def epsSeedW (A:Ew) (v w:W):W:=w+A v+(2:F) • A w

theorem cancel_one_plus_square (C:Ew) (u:F) (hC:C^2=0) (z:W)
    (h:((1+u • C:Ew)^2) z=0):z=0:=by
  let D:=u • C
  have hD:D*D=0:=by
    dsimp [D]; rw [smul_mul_assoc,mul_smul_comm,←pow_two,hC,smul_zero,smul_zero]
  have hi:(1-D)*(1+D)=1:=by
    calc (1-D)*(1+D)=1-D*D:=by noncomm_ring
         _=1:=by rw [hD,sub_zero]
  have hi2:(1-D)^2*(1+D)^2=1:=by
    calc (1-D)^2*(1+D)^2=(1-D)*((1-D)*(1+D))*(1+D):=by noncomm_ring
         _=1:=by rw [hi,mul_one,hi]
  change ((1+D:Ew)^2) z=0 at h
  have hh:=LinearMap.congr_fun hi2 z
  rw [Module.End.mul_apply,h,map_zero,Module.End.one_apply] at hh
  exact hh.symm

theorem repeat_eps_Jcube (T A:Ew) (v w:W)
    (hzero:ev T (Ppoly 1 1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly 1 1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly 1 1)*(-A+1-(T-A)*(T-A))=0)
    (hA4:A^4=0)
    (hSrc:∀ u:F,u≠0→epsSource T A v w u=0)
    (hGen:Generated A T (epsSeedV T A v w) (epsSeedW A v w)):
    (T-1)^3=0:=by
  let J:=T-1
  let P:=J^3
  obtain ⟨hPP,hPT,hPAP⟩:=projector_core T A hzero hplus hminus
  let C:=P*A
  have hPA:P*A=C*P:=hPAP
  have hCP:C*P=C:=hPAP.symm
  have hPT':P*T=(-1:Ew)*P:=by rw [neg_one_mul]; exact hPT
  have hC4:C^4=0:=by
    have h:=inter_pow P A C hPA 4
    rw [hA4,mul_zero] at h
    have hp:C^4*P=C^4:=by rw [pow_succ,mul_assoc,hCP,←pow_succ]
    rw [hp] at h
    exact h.symm
  have hIntD (u:F):P*(T+u • A)=((-1:Ew)+u • C)*P:=by
    rw [mul_add,add_mul,hPT',mul_smul_comm,hPA,smul_mul_assoc]
  have hIntA (u:F):P*(u • A)=(u • C)*P:=by
    rw [mul_smul_comm,hPA,smul_mul_assoc]
  have h2:(2:F)= -1:=by decide
  have hC2:C^2=0:=by
    let D:=T+A
    let D':=(-1:Ew)+C
    have hD:P*D=D'*P:=by simpa using hIntD 1
    have hQ:=ev_intertwine P D D' hD (Ppoly 1 1)
    have hO:=inter_sub P (A+1) (C+1) (D*D) (D'*D')
      (inter_add P A C 1 1 hPA (inter_one P))
      (inter_mul P D D' D D' hD hD)
    have hI:=inter_mul P (ev D (Ppoly 1 1)) (ev D' (Ppoly 1 1))
      (A+1-D*D) (C+1-D'*D') hQ hO
    have hh:ev D' (Ppoly 1 1)*(C+1-D'*D')*P=0:=by
      rw [←hI,hplus,mul_zero]
    have hD1:D'-1=1+C:=by
      dsimp [D']; have ht:(2:Ew)= -1:=two_eq_neg_one Ew
      calc -1+C-1= -(2:Ew)+C:=by noncomm_ring <;> norm_num [two_nsmul] <;> abel
           _=1+C:=by rw [ht,neg_neg]
    have hD2:C+1-D'*D'= -(C^2):=by
      dsimp [D']
      calc C+1-(-1+C)*(-1+C)=(C+(2:Ew)*C)-C^2:=by noncomm_ring
           _= -(C^2):=by rw [two_eq_neg_one Ew,neg_one_mul,add_neg_cancel,zero_sub]
    have hC2P:C^2*P=C^2:=by rw [pow_two,mul_assoc,hCP]
    rw [quad_repeat,hD1,hD2,mul_assoc,neg_mul,hC2P,mul_neg] at hh
    have hAnn:(1+C)^2*C^2=0:=neg_eq_zero.mp hh
    have hInv:(1-C+C^2-C^3)*(1+C)=1:=by
      calc _=1-C^4:=by noncomm_ring
           _=1:=by rw [hC4,sub_zero]
    have hInv2:(1-C+C^2-C^3)^2*(1+C)^2=1:=by
      calc _=(1-C+C^2-C^3)*((1-C+C^2-C^3)*(1+C))*(1+C):=by noncomm_ring
           _=1:=by rw [hInv,mul_one,hInv]
    calc C^2=((1-C+C^2-C^3)^2*(1+C)^2)*C^2:=by rw [hInv2,one_mul]
         _=0:=by rw [mul_assoc,hAnn,mul_zero]

  have hProjSrc (u:F) (hu:u≠0):
      ev ((-1:Ew)+u • C) (Ppoly 1 1)
        ((2:F) • (((-1:Ew)+u • C) (P v))-P v+
          u • (((-1:Ew)+u • C) (P w)))=0:=by
    let D:=T+u • A
    let D':=(-1:Ew)+u • C
    have hD:P*D=D'*P:=hIntD u
    have hQ:=ev_intertwine P D D' hD (Ppoly 1 1)
    have hd (x:W):P (D x)=D' (P x):=LinearMap.congr_fun hD x
    have hq (x:W):P (ev D (Ppoly 1 1) x)=ev D' (Ppoly 1 1) (P x):=
      LinearMap.congr_fun hQ x
    have hh:=congrArg P (hSrc u hu)
    change P (ev D (Ppoly 1 1) ((2:F) • D v-v+u • D w))=P 0 at hh
    rw [hq,map_add,map_sub,map_smul,map_smul,hd,hd,map_zero] at hh
    exact hh
  have hCancel (u:F) (hu:u≠0):
      (2:F) • (((-1:Ew)+u • C) (P v))-P v+
        u • (((-1:Ew)+u • C) (P w))=0:=by
    have hh:=hProjSrc u hu
    rw [quad_repeat] at hh
    have he:(-1:Ew)+u • C-1=1+u • C:=by
      calc _= -(2:Ew)+u • C:=by noncomm_ring <;> norm_num [two_nsmul] <;> abel
           _= _:=by rw [two_eq_neg_one Ew,neg_neg]
    rw [he] at hh
    exact cancel_one_plus_square C u hC2 _ hh
  have hp1: -(C (P v))-P w+C (P w)=0:=by
    have hh:=hCancel 1 one_ne_zero
    simp [h2,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,
      Module.End.one_apply,map_neg] at hh ⊢ <;> linear_combination (norm:=module) hh
  have hm1:C (P v)+P w+C (P w)=0:=by
    have hh:=hCancel (-1) (neg_ne_zero.mpr one_ne_zero)
    simp [h2,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,
      Module.End.one_apply,map_neg,neg_one_smul] at hh ⊢ <;> linear_combination (norm:=module) hh
  have hCW:C (P w)=0:=by
    have hh:(2:F) • C (P w)=0:=by linear_combination (norm:=module) hp1+hm1
    exact (smul_eq_zero.mp hh).resolve_left (by decide)
  have hw:P w= -(C (P v)):=by rw [hCW,add_zero] at hm1; exact eq_neg_of_add_eq_zero_right hm1
  have hCC:C (C (P v))=0:=by
    change (C*C) (P v)=0
    rw [←pow_two,hC2]
    rfl
  let L:Submodule F W:=LinearMap.ker P
  have hA:∀x∈L,A x∈L:=by
    intro x hx
    change P x=0 at hx
    change P (A x)=0
    have hh:=LinearMap.congr_fun hPA x
    simpa [Module.End.mul_apply,hx] using hh
  have hT:∀x∈L,T x∈L:=by
    intro x hx
    change P x=0 at hx
    change P (T x)=0
    have hh:=LinearMap.congr_fun hPT' x
    simpa [Module.End.mul_apply,hx] using hh
  have hV:epsSeedV T A v w∈L:=by
    change P (epsSeedV T A v w)=0
    have ha (x:W):P (A x)=C (P x):=LinearMap.congr_fun hPA x
    have ht (x:W):P (T x)= -(P x):=by simpa [Module.End.mul_apply] using LinearMap.congr_fun hPT' x
    simp [epsSeedV,map_add,map_smul,map_sub,ht,ha,h2,hw,hCW,hCC] <;> module
  have hW:epsSeedW A v w∈L:=by
    change P (epsSeedW A v w)=0
    have ha (x:W):P (A x)=C (P x):=LinearMap.congr_fun hPA x
    simp [epsSeedW,map_add,map_smul,ha,h2,hw,hCW,hCC]
  have hL:L=⊤:=hGen L hV hW hA hT
  apply LinearMap.ext
  intro x
  have hx:x∈L:=by rw [hL]; exact Submodule.mem_top
  exact hx

end P036F3Epsilon
