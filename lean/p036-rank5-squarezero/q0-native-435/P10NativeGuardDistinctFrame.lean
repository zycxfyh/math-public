import P10NativeGuardPencilCases

/-! UNCOMPILED distinct-root generalized projections using the native
scalar polynomial CRT witnesses. No algebraic closure, basis search,
matrix characteristic polynomial or asserted Jordan decomposition. -/
noncomputable section
namespace P10NativeGuardDistinctFrame
open Polynomial P10NativeGuardScalarPolys RankFiveQ1IdempotentSourceQuartic
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

def pairTail(T:E)(r s:K):E:=(T-r • 1)*(T-s • 1)

theorem pairTail_aeval(T:E)(r s:K):
    aeval T ((X-C r)*(X-C s))=pairTail T r s:=by
  simp [pairTail,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one]

theorem pairTail_eq_quad(T:E)(r s:K):
    pairTail T r s=quad T (-(r+s)) (r*s):=by
  simp [pairTail,quad,pow_two,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
    smul_smul,one_mul,mul_one]
  module

theorem scalar_factor_commute(T:E)(r s:K):
    Commute (T-r • 1) (T-s • 1):=by
  have hr:aeval T (X-C r)=T-r • 1:=by simp [Polynomial.aeval_C,Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one]
  have hs:aeval T (X-C s)=T-s • 1:=by simp [Polynomial.aeval_C,Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one]
  rw [←hr,←hs]
  exact evaluated_commute T _ _

theorem ann_of_dvd(T:E)(p q:K[X])(hp:aeval T p=0)(h:p∣q):aeval T q=0:=by
  obtain ⟨a,rfl⟩:=h
  rw [map_mul,hp,zero_mul]

theorem ann_on_A_of_dvd(T A:E)(p q:K[X])(hp:aeval T p*A=0)(h:p∣q):
    aeval T q*A=0:=by
  obtain ⟨a,rfl⟩:=h
  rw [map_mul,(evaluated_commute T p a).eq,mul_assoc,hp,mul_zero]

structure Frame(T A:E)(r s:K) where
  R:E
  S:E
  Jr:E
  Js:E
  split:R+S=1
  r_comm:Commute R T
  s_comm:Commute S T
  rt:T*R=r • R+Jr
  st:T*S=s • S+Js
  rj:T*Jr=r • Jr
  sj:T*Js=s • Js
  rA:T*(R*A)=r • (R*A)
  sA:T*(S*A)=s • (S*A)
  pr:pairTail T r s*R=(r-s) • Jr
  ps:pairTail T r s*S=(s-r) • Js

theorem root_frame(T A:E)(r s:K)(hrs:r≠s)
    (hP:(pairTail T r s)^2=0)(hPA:pairTail T r s*A=0):
    Nonempty (Frame T A r s):=by
  let lr:K[X]:=X-C r
  let ls:K[X]:=X-C s
  let p:=lr*ls
  have hpEval:aeval T p=pairTail T r s:=pairTail_aeval T r s
  have hpEval2:aeval T (p^2)=0:=by rw [map_pow,hpEval,hP]
  obtain ⟨e,f,hsum,he,hf⟩:=squared_projector_polys r s hrs
  change ls^2∣e at he
  change lr^2∣f at hf
  let R:=aeval T e
  let S:=aeval T f
  let Jr:=(T-r • 1)*R
  let Js:=(T-s • 1)*S
  have hEqR:R+S=1:=by rw [←map_add,hsum,map_one]
  have hrComm:Commute R T:=by
    have h:=evaluated_commute T e X
    simpa [R,Polynomial.aeval_X] using h
  have hsComm:Commute S T:=by
    have h:=evaluated_commute T f X
    simpa [S,Polynomial.aeval_X] using h
  have hR2:(T-r • 1)^2*R=0:=by
    have hd:p^2∣lr^2*e:=by
      obtain ⟨u,hu⟩:=he
      refine ⟨u,?_⟩
      rw [hu]
      dsimp [p]
      ring
    have hh:=ann_of_dvd T (p^2) (lr^2*e) hpEval2 hd
    simpa [lr,R,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,map_pow,map_mul,map_sub] using hh
  have hS2:(T-s • 1)^2*S=0:=by
    have hd:p^2∣ls^2*f:=by
      obtain ⟨u,hu⟩:=hf
      refine ⟨u,?_⟩
      rw [hu]
      dsimp [p]
      ring
    have hh:=ann_of_dvd T (p^2) (ls^2*f) hpEval2 hd
    simpa [ls,S,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,map_pow,map_mul,map_sub] using hh
  have hRJ:T*Jr=r • Jr:=by
    have hh:(T-r • 1)*Jr=0:=by dsimp [Jr];rw [←mul_assoc,←pow_two,hR2]
    rw [sub_mul,smul_mul_assoc,one_mul] at hh
    exact sub_eq_zero.mp hh
  have hSJ:T*Js=s • Js:=by
    have hh:(T-s • 1)*Js=0:=by dsimp [Js];rw [←mul_assoc,←pow_two,hS2]
    rw [sub_mul,smul_mul_assoc,one_mul] at hh
    exact sub_eq_zero.mp hh
  have hRA:T*(R*A)=r • (R*A):=by
    have hd:p∣lr*e:=by
      obtain ⟨u,hu⟩:=he
      refine ⟨ls*u,?_⟩
      rw [hu]
      dsimp [p]
      ring
    have hpA:aeval T p*A=0:=by rw [hpEval,hPA]
    have hh:=ann_on_A_of_dvd T A p (lr*e) hpA hd
    simp only [map_mul,map_sub,lr,R,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,←mul_assoc] at hh
    rw [mul_assoc,sub_mul,smul_mul_assoc,one_mul] at hh
    exact sub_eq_zero.mp hh
  have hSA:T*(S*A)=s • (S*A):=by
    have hd:p∣ls*f:=by
      obtain ⟨u,hu⟩:=hf
      refine ⟨lr*u,?_⟩
      rw [hu]
      dsimp [p]
      ring
    have hpA:aeval T p*A=0:=by rw [hpEval,hPA]
    have hh:=ann_on_A_of_dvd T A p (ls*f) hpA hd
    simp only [map_mul,map_sub,ls,S,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,←mul_assoc] at hh
    rw [mul_assoc,sub_mul,smul_mul_assoc,one_mul] at hh
    exact sub_eq_zero.mp hh
  have hTR:T*R=r • R+Jr:=by dsimp [Jr];simp [sub_mul,smul_mul_assoc] <;> abel
  have hTS:T*S=s • S+Js:=by dsimp [Js];simp [sub_mul,smul_mul_assoc] <;> abel
  have hPR:pairTail T r s*R=(r-s) • Jr:=by
    rw [pairTail,(scalar_factor_commute T r s).eq,mul_assoc]
    change (T-s • 1)*Jr=(r-s) • Jr
    rw [sub_mul,smul_mul_assoc,one_mul,hRJ,sub_smul]
  have hPS:pairTail T r s*S=(s-r) • Js:=by
    rw [pairTail,mul_assoc]
    change (T-r • 1)*Js=(s-r) • Js
    rw [sub_mul,smul_mul_assoc,one_mul,hSJ,sub_smul]
  exact ⟨⟨R,S,Jr,Js,hEqR,hrComm,hsComm,hTR,hTS,hRJ,hSJ,hRA,hSA,hPR,hPS⟩⟩

theorem frame_total(T A:E)(r s:K)(F:Frame T A r s):
    T=r • F.R+s • F.S+F.Jr+F.Js:=by
  calc
    _=T*(F.R+F.S):=by rw [F.split,mul_one]
    _=_:=by rw [mul_add,F.rt,F.st];abel

theorem frame_TA(T A:E)(r s:K)(F:Frame T A r s):
    T*A=r • (F.R*A)+s • (F.S*A):=by
  calc
    _=T*((F.R+F.S)*A):=by rw [F.split,one_mul]
    _=_:=by rw [add_mul,mul_add,F.rA,F.sA]

/-- A² P0=0 gives the exact nil-component kills by the nonzero root gap. -/
theorem frame_Jkill(T A:E)(r s:K)(F:Frame T A r s)(hrs:r≠s)
    (h:A^2*pairTail T r s=0):A^2*F.Jr=0∧A^2*F.Js=0:=by
  have hr:=congrArg (fun z:E=>z*F.R) h
  rw [zero_mul,mul_assoc,F.pr,mul_smul_comm] at hr
  have hs:=congrArg (fun z:E=>z*F.S) h
  rw [zero_mul,mul_assoc,F.ps,mul_smul_comm] at hs
  exact ⟨P10NativeGuardRepeatedEps.cancel_scalar _ (sub_ne_zero.mpr hrs) _ hr,
    P10NativeGuardRepeatedEps.cancel_scalar _ (sub_ne_zero.mpr hrs.symm) _ hs⟩

#print axioms root_frame
#print axioms frame_Jkill
end P10NativeGuardDistinctFrame
