import P10NativeGuardDistinctFrame
import P10NativeGuardGenericCoefficients
import P10NativeGuardDistinctPaths
import P10NativeGuardWordFinish

/-! UNCOMPILED actual distinct-root consumer. It binds the precise
F1/F2/F3 coefficients to the previously defined native root frame
and path separation. All exceptional-root and nil parts are explicit. -/
noncomputable section
namespace P10NativeGuardDistinctResult
open Polynomial P10NativeGuardScalarPolys P10NativeGuardDistinctFrame
open P10NativeGuardDistinctPaths P10NativeGuardPencilCases P10NativeGuardPencilTransport
open P10NativeGuardRepeatedEps P10NativeGuardGenericCoefficients P10NativeGuardFormalChart
open P10NativeGuardWordFinish RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

def C1(T A:E)(p1:K):E:=T*A+A*T+p1 • A
def cross0(T:E)(ε:K):E:=(T-ε • 1)*((2:K) • T-1)

theorem C1_comm(T A:E)(p1 p0:K):
    C1 T A p1*T-T*C1 T A p1=A*quad T p1 p0-quad T p1 p0*A:=by
  simp [C1,quad,pow_two,mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,mul_assoc] <;> module

theorem C1_TA_zero(T A:E)(p1 p0:K)
    (hp:quad T p1 p0*A=0)(hc:C1 T A p1*A=0):
    C1 T A p1*(T*A)=0:=by
  have hq:quad T p1 p0*(A*A)=0:=by rw [←mul_assoc,hp,zero_mul]
  have hh:=congrArg (fun z:E=>z*A) (C1_comm T A p1 p0)
  simp only [sub_mul,mul_assoc,hc,hp,hq,mul_zero,zero_mul,sub_zero] at hh
  exact hh

theorem C1_sq_zero(T A:E)(p1 p0:K)
    (hp:quad T p1 p0*A=0)(hc:C1 T A p1*A=0):
    (C1 T A p1)^2=0:=by
  have hh:=C1_TA_zero T A p1 p0 hp hc
  rw [pow_two]
  nth_rewrite 2 [C1]
  rw [mul_add,mul_add,hh,←mul_assoc,hc,zero_mul,mul_smul_comm,hc,smul_zero,zero_add,zero_add]

set_option maxHeartbeats 800000 in
/-- Consequences of the exact second F3 and F1 coefficients. -/
theorem distinct_local(T A:E)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hP:(qpoly T A p1 p0)^2=0)(hPA:qpoly T A p1 p0*C A=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0):
    quad T p1 p0*A=0∧C1 T A p1*A=0∧A^3=0∧
    A^2*quad T p1 p0=0∧quad T p1 p0*cross0 T ε=0∧A^2*cross0 T ε=0:=by
  obtain ⟨hp,hc,ha⟩:=distinct_PA_coeffs T A p1 p0 hPA
  change C1 T A p1*A=0 at hc
  have hC2:=C1_sq_zero T A p1 p0 hp hc
  obtain ⟨hP0,hP1,hP2,hP3,hP4⟩:=P2_coefficients T A p1 p0 hP
  have hPA2:quad T p1 p0*A^2=0:=by rw [pow_two,←mul_assoc,hp,zero_mul]
  change quad T p1 p0*A^2+(C1 T A p1)^2+A^2*quad T p1 p0=0 at hP2
  rw [hPA2,hC2,zero_add,zero_add] at hP2
  obtain ⟨h0,h1,h2,h3,h4⟩:=operator_coeffs_generic T A ε p1 p0 hTwo hThree hOp
  have he:(2:K) • (T*A+A*T-A)=(2:K) • (C1 T A p1-(p1+1) • A):=by
    unfold C1;module
  have hc0:C1 T A p1*((2:K) • (T*A+A*T-A))=0:=by
    rw [he,mul_smul_comm,mul_sub,←pow_two,hC2,mul_smul_comm,hc,smul_zero,sub_self,smul_zero]
  change A^2*cross0 T ε+C1 T A p1*((2:K) • (T*A+A*T-A))+
    quad T p1 p0*((2:K) • A^2)=0 at h2
  rw [hc0,mul_smul_comm,hPA2,smul_zero,add_zero,add_zero] at h2
  exact ⟨hp,hc,ha,hP2,h0,h2⟩

/-- Diagonal action C1 kills each projected part of any actual A image. -/
theorem C1_kill_projected(T A:E)(p1 p0 r s:K)(F:Frame T A r s)(hrs:r≠s)
    (hp:quad T p1 p0*A=0)(hc:C1 T A p1*A=0):
    C1 T A p1*(F.R*A)=0∧C1 T A p1*(F.S*A)=0:=by
  let B:=C1 T A p1
  have hTA:B*(T*A)=0:=C1_TA_zero T A p1 p0 hp hc
  have hsum:B*(F.R*A)+B*(F.S*A)=0:=by
    rw [←mul_add,←add_mul,F.split,one_mul]
    exact hc
  have hw:r • (B*(F.R*A))+s • (B*(F.S*A))=0:=by
    rw [frame_TA T A r s F,mul_add,mul_smul_comm,mul_smul_comm] at hTA
    exact hTA
  have he:(r-s) • (B*(F.R*A))=0:=by
    linear_combination (norm:=module) hw-s • hsum
  have hr:B*(F.R*A)=0:=cancel_scalar _ (sub_ne_zero.mpr hrs) _ he
  rw [hr,zero_add] at hsum
  exact ⟨hr,hsum⟩

/-- A root's diagonal block must vanish after an A-image, by separating
the two distinct scalar root actions. -/
theorem same_path_zero(T A R:E)(p1 r s:K)(hrs:r≠s)
    (hp1:p1=-(r+s))(hRT:Commute R T)
    (hTR:T*(R*A)=r • (R*A))
    (hC:C1 T A p1*(R*A)=0):R*A*R*A=0:=by
  have he:C1 T A p1*(R*A)=T*(A*R*A)-s • (A*R*A):=by
    unfold C1
    simp only [add_mul,smul_mul_assoc,mul_assoc,hTR,mul_smul_comm,hp1]
    module
  rw [he] at hC
  have hTA:T*(R*A*R*A)=r • (R*A*R*A):=by
    calc
      _=(T*(R*A))*(R*A):=by noncomm_ring
      _=_:=by rw [hTR,smul_mul_assoc] <;> noncomm_ring
  have hh:=congrArg (fun z:E=>R*z) hC
  rw [mul_zero,mul_sub,mul_smul_comm,←mul_assoc R T,hRT.eq,mul_assoc T R,
    show R*(A*R*A)=R*A*R*A by noncomm_ring,hTA] at hh
  have hz:(r-s) • (R*A*R*A)=0:=by
    simpa [sub_smul,mul_assoc] using hh
  exact cancel_scalar _ (sub_ne_zero.mpr hrs) _ hz

/-- A C1 on one generalized-root component is just the corresponding
same-root first A-path, plus the nil correction (annihilated by A²). -/
theorem AC1_on_root(T A R S Z J:E)(p1 r s:K)
    (hp1:p1=-(r+s))(hSplit:R+S=1)
    (hTA:T*A=r • (R*A)+s • (S*A))
    (hTZ:T*Z=r • Z+J)(hJ:A^2*J=0):
    A*C1 T A p1*Z=(r-s) • (A*R*A*Z):=by
  have hA2:A^2=A*R*A+A*S*A:=by
    calc
      _=A*(R+S)*A:=by rw [hSplit,mul_one,pow_two]
      _=_:=by noncomm_ring
  have he:A*C1 T A p1*Z=A*(T*A)*Z+A^2*(T*Z)+p1 • (A^2*Z):=by
    simp [C1,pow_two,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  rw [he,hTA,hTZ]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hJ,add_zero]
  rw [hA2,hp1]
  simp only [add_mul,smul_add,mul_assoc]
  module

theorem cross_eigen(T Z:E)(ε r:K)(h:T*Z=r • Z):
    cross0 T ε*Z=((r-ε)*(2*r-1)) • Z:=by
  have hi:((2:K) • T-1)*Z=(2*r-1) • Z:=by
    rw [sub_mul,smul_mul_assoc,one_mul,h,smul_smul,sub_smul,one_smul]
  have ho:(T-ε • 1)*Z=(r-ε) • Z:=by rw [sub_mul,smul_mul_assoc,one_mul,h,sub_smul]
  unfold cross0
  rw [mul_assoc,hi,mul_smul_comm,ho,smul_smul,mul_comm]

/-- The only exceptional source scalar a_i=0 gives c_i≠0, so the
generalized nil part vanishes, and A² kills that whole root space. -/
theorem exceptional_R(T A:E)(ε r s:K)(F:Frame T A r s)(hrs:r≠s)
    (hd:2*ε-1≠0)
    (hp:pairTail T r s*cross0 T ε=0)(ha:A^2*cross0 T ε=0)
    (he:r+ε-1=0):A^2*F.R=0:=by
  have hr:r=1-ε:=by linear_combination he
  let c:K:=(r-ε)*(2*r-1)
  have hc:c≠0:=by
    have h:c=(2*ε-1)^2:=by dsimp [c];rw [hr];ring
    rw [h];exact pow_ne_zero _ hd
  have hComm:Commute (cross0 T ε) (pairTail T r s):=by
    have h1:aeval T (crossing ε)=cross0 T ε:=by simp [crossing,cross0,
      Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,smul_mul_assoc]
    rw [←h1,←pairTail_aeval]
    exact evaluated_commute T _ _
  have hJ:cross0 T ε*(pairTail T r s*F.R)=0:=by
    rw [←mul_assoc,hComm.eq,hp,zero_mul]
  rw [F.pr,mul_smul_comm,cross_eigen T F.Jr ε r F.rj,smul_smul] at hJ
  have hj0:F.Jr=0:=cancel_scalar _ (mul_ne_zero (sub_ne_zero.mpr hrs) hc) _ hJ
  have hTR:T*F.R=r • F.R:=by rw [F.rt,hj0,add_zero]
  have hh:=congrArg (fun z:E=>z*F.R) ha
  rw [zero_mul,mul_assoc,cross_eigen T F.R ε r hTR,mul_smul_comm] at hh
  exact cancel_scalar c hc _ hh

#print axioms distinct_local
#print axioms same_path_zero
#print axioms AC1_on_root
#print axioms exceptional_R
end P10NativeGuardDistinctResult
