import P036F3EpsilonWordLift
/- UNCOMPILED actual repeated-row joint nilpotence specialization. Reuses
   original pointwise-side and invariant-kernel word theorem. -/
namespace P036F3Epsilon
open P036F3PointwiseCert P036F3PointwiseSound RankFiveQ1DoubleWord
open P036F3EpsilonCert
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

theorem repeated_joint12 (T A:Ew)
    (hzero:ev T (Ppoly 1 1)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly 1 1)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly 1 1)*(-A+1-(T-A)*(T-A))=0)
    (hA4:A^4=0) (hJ3:(T-1)^3=0):
    ∀l:List Bool,12≤l.length→word A (T-1) l=0:=by
  let J:=T-1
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
  have hA:∀x∈K,A x∈K:=stable_common Mp Mm A Vp Vm hPA hMA
  have hJ:∀x∈K,J x∈K:=stable_common Mp Mm J Up Um hPJ' hMJ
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

  have haK:∀x∈K,J (A x)= -(A (J x)):=by
    intro x hx
    exact eq_neg_of_add_eq_zero_left (hKrels x hx).1
  exact joint_from_two_kernels A J Mp Mm Vp Up Vm Um hPA hPJ' hpc hMA hMJ hmc hA4 hJ3 haK

end P036F3Epsilon
