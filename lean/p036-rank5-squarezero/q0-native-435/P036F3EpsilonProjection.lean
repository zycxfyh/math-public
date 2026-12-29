import P036F3PointwiseOriginal
/- UNCOMPILED. Repeated epsilon row P=(X−1)^2 over F3:
   explicit invariant projector without constructing any quotient. -/
namespace P036F3Epsilon
open P036F3PointwiseCert P036F3PointwiseSound
open P036F3PointwiseOriginal
open scoped BigOperators

variable {R:Type*}[Ring R][Algebra F R]

theorem quad_repeat (X:R):ev X (Ppoly 1 1)=(X-1)^2:=by
  rw [eval_quad]
  simp [sc]
  calc X*X+X+1=X*X-(2:R)*X+1:=by rw [two_eq_neg_one R,neg_one_mul]; noncomm_ring
       _=(X-1)^2:=by noncomm_ring

theorem eps_J_relation (T:R) (h:ev T (Ppoly 1 1)*(1-T*T)=0):
    (T-1)^3=(T-1)^4:=by
  let J:=T-1
  have hT:T=1+J:=by dsimp [J]; abel
  have hZ:1-T*T=J-J*J:=by
    rw [hT]
    calc 1-(1+J)*(1+J)= -(2:R)*J-J*J:=by noncomm_ring
         _=J-J*J:=by rw [two_eq_neg_one R,neg_neg,one_mul]
  rw [quad_repeat,hZ] at h
  have hz:J^3-J^4=0:=by
    calc J^3-J^4=J^2*(J-J*J):=by noncomm_ring
         _=0:=h
  exact sub_eq_zero.mp hz

theorem inter_pow (M X Y:R) (h:M*X=Y*M) (n:Nat): M*X^n=Y^n*M:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,pow_succ,←mul_assoc,ih,mul_assoc,h,←mul_assoc]

theorem comm_cube_intertwine (M J A X Y:R)
    (hJ:M*J=X*M) (hA:M*A=Y*M) (hXY:X*Y=Y*X):
    M*(J^3*A-A*J^3)=0:=by
  have hP:=inter_pow M J X hJ 3
  have hc:Commute X Y:=hXY
  have hc3 : X^3*Y=Y*X^3:=hc.pow_left 3
  rw [mul_sub,←mul_assoc M (J^3) A,hP,mul_assoc (X^3) M A,hA,←mul_assoc,
    ←mul_assoc M A (J^3),hA,mul_assoc Y M (J^3),hP,←mul_assoc,hc3,sub_self]

section Module
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

-- The only hypotheses are the three actual pointwise F1 values.
theorem projector_core (T A:Ew)
    (hzero:ev T (Ppoly 1 1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly 1 1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly 1 1)*(-A+1-(T-A)*(T-A))=0):
    let J:=T-1
    let P:=J^3
    P*P=P ∧ P*T= -P ∧ P*A=P*A*P := by
  let J:=T-1
  let P:=J^3
  have hj34:J^3=J^4:=eps_J_relation T hzero
  have hJP:J*P=P:=by change J*J^3=J^3; rw [←pow_succ',←hj34]
  have hPJ:P*J=P:=by change J^3*J=J^3; rw [←pow_succ,←hj34]
  have hPP:P*P=P:=by
    change P*J^3=P
    calc P*J^3=((P*J)*J)*J:=by noncomm_ring
         _=P:=by rw [hPJ,hPJ,hPJ]
  have hPT:P*T= -P:=by
    have ht:T=J+1:=by dsimp [J]; abel
    rw [ht,mul_add,hPJ,mul_one]
    calc P+P=(2:Ew)*P:=by noncomm_ring
         _= -P:=by rw [two_eq_neg_one Ew,neg_one_mul]

  let r:=rowFor 1 1
  have hg:good r=true:=rowFor_good 1 1
  have hi:r.p0=1 ∧ r.p1=1:=rowFor_indices 1 1
  let X:=T+A
  let Y:=T-A
  let Mp:=ev X (Ppoly 1 1)
  let Mm:=ev Y (Ppoly 1 1)
  let K:Submodule F W:=LinearMap.ker Mp⊓LinearMap.ker Mm
  let Up:=ev X f0poly-1
  let Vp:=ev X aPoly
  let Um:=ev Y f0poly-1
  let Vm:= -ev Y aPoly
  obtain ⟨pa,pt,_,_⟩:=pointwise_side r hg T A
      (by simpa [hi.1,hi.2] using hzero)
      (by simpa [hi.1,hi.2] using hplus)
      (by simpa [hi.1,hi.2] using hminus)
  obtain ⟨ma,mt,_,_⟩:=pointwise_side r hg T (-A)
      (by simpa [hi.1,hi.2] using hzero)
      (by simpa [hi.1,hi.2,sub_eq_add_neg] using hminus)
      (by simpa [hi.1,hi.2] using hplus)
  have hPA:Mp*A=Vp*Mp:=by simpa [Mp,Vp,X,hi.1,hi.2] using pa
  have hPT':Mp*T=ev X f0poly*Mp:=by simpa [Mp,X,hi.1,hi.2] using pt
  have hMA:Mm*A=Vm*Mm:=by
    have hh:=congrArg Neg.neg ma
    simpa [Mm,Vm,Y,hi.1,hi.2,sub_eq_add_neg,mul_neg,neg_mul] using hh
  have hMT:Mm*T=ev Y f0poly*Mm:=by
    simpa [Mm,Y,hi.1,hi.2,sub_eq_add_neg] using mt
  have hPJ':Mp*J=Up*Mp:=inter_sub Mp T _ 1 1 hPT' (inter_one Mp)
  have hMJ:Mm*J=Um*Mm:=inter_sub Mm T _ 1 1 hMT (inter_one Mm)
  have hpc:Up*Vp=Vp*Up:=by
    dsimp [Up,Vp]; rw [sub_mul,mul_sub,ev_pair_comm,one_mul,mul_one]
  have hmc:Um*Vm=Vm*Um:=by
    dsimp [Um,Vm]; rw [mul_neg,neg_mul,sub_mul,mul_sub,ev_pair_comm,one_mul,mul_one]
  have hCJp:Mp*(P*A-A*P)=0:=comm_cube_intertwine Mp J A Up Vp hPJ' hPA hpc
  have hCJm:Mm*(P*A-A*P)=0:=comm_cube_intertwine Mm J A Um Vm hMJ hMA hmc
  have hA:∀x∈K,A x∈K:=stable_common Mp Mm A Vp Vm hPA hMA
  have hJ:∀x∈K,J x∈K:=stable_common Mp Mm J Up Um hPJ' hMJ
  have hPmem (x:W) (hx:x∈K):P x∈K:=by
    change (J^3) x∈K
    simp only [pow_succ,Module.End.mul_apply,Module.End.one_apply]
    exact hJ _ (hJ _ (hJ _ hx))
  have hmp:Mp=(J+A)*(J+A):=by
    dsimp [Mp,X,J]
    rw [quad_repeat]
    noncomm_ring
  have hmm:Mm=(J-A)*(J-A):=by
    dsimp [Mm,Y,J]
    rw [quad_repeat]
    noncomm_ring
  have hKrels (x:W) (hx:x∈K):J (A x)+A (J x)=0 ∧ J (J x)+A (A x)=0:=by
    have h1:Mp x=0:=hx.1
    have h2:Mm x=0:=hx.2
    rw [hmp] at h1
    rw [hmm] at h2
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub] at h1 h2
    have hTwo:(2:F)≠0:=by decide
    constructor
    · have hh:(2:F) • (J (A x)+A (J x))=0:=by
        linear_combination (norm:=module) h1-h2
      exact (smul_eq_zero.mp hh).resolve_left hTwo
    · have hh:(2:F) • (J (J x)+A (A x))=0:=by
        linear_combination (norm:=module) h1+h2
      exact (smul_eq_zero.mp hh).resolve_left hTwo
  have hPK (x:W) (hx:x∈K):P x=0:=by
    let z:=P x
    have hzk:z∈K:=hPmem x hx
    have hJz:J z=z:=by
      exact LinearMap.congr_fun hJP x
    obtain ⟨ha,hs⟩:=hKrels z hzk
    have hAz:J (A z)= -(A z):=by rw [hJz] at ha; exact eq_neg_of_add_eq_zero_left ha
    have hz3:(J^3) (A z)= -(A z):=by
      simp [pow_succ',Module.End.mul_apply,Module.End.one_apply,hAz,map_neg]
    have hz4:(J^4) (A z)=A z:=by
      simp [pow_succ',Module.End.mul_apply,Module.End.one_apply,hAz,map_neg]
    have hh:=LinearMap.congr_fun hj34 (A z)
    rw [hz3,hz4] at hh
    have h2:(2:F) • (A z)=0:=by
      calc (2:F) • (A z)=A z+A z:=by rw [two_smul]
           _= -(A z)+A z:=by rw [hh]
           _=0:=neg_add_cancel _
    have hAz0:A z=0:=(smul_eq_zero.mp h2).resolve_left (by decide)
    rw [hJz,hJz,hAz0,map_zero,add_zero] at hs
    exact hs
  have hKerStable (x:W) (hx:P x=0):P (A x)=0:=by
    have hc:((P*A-A*P) x)∈K:=into_common Mp Mm _ hCJp hCJm x
    have hc':P (A x)∈K:=by
      simpa [Module.End.mul_apply,LinearMap.sub_apply,hx] using hc
    have h:=hPK _ hc'
    change (P*P) (A x)=0 at h
    rw [hPP] at h
    exact h
  have hPAP:P*A=P*A*P:=by
    apply LinearMap.ext
    intro x
    have hx:P (x-P x)=0:=by
      rw [map_sub,←Module.End.mul_apply,hPP,sub_self]
    have hh:=hKerStable (x-P x) hx
    simp only [map_sub] at hh
    exact sub_eq_zero.mp hh
  exact ⟨hPP,hPT,hPAP⟩

end Module
end P036F3Epsilon
