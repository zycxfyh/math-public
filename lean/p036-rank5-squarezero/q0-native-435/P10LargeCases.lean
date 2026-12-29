import P10LargePencil
import P10NativeGuardRepeatedIntegration
import P10NativeGuardRepeatedResult
import P10NativeGuardDistinctPrelude
import P10NativeGuardDistinctResult

/-! New characteristic-independent wrappers: use arbitrary five-point interpolation and exact prior algebraic proof declarations. Original accepted sources/objects remain unchanged. -/
noncomputable section
set_option maxHeartbeats 1500000

namespace P10NativeGuardRepeatedIntegration
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardFormalValues P10NativeGuardScalarPolys P10NativeGuardPencilCases
open P10NativeGuardRepeatedEps P10NativeGuardRepeatedHalf
open RankFiveQ1IdempotentSourceQuartic P10NativeGuardCoefficients
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem repeat_source_coeffs_five(T A:E)(v w:W)(ε b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hA3:(A^3) w=0)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    let N:=T-b • 1
    let M1:=N*A+A*N
    let K1:=N^2*A+N*A*N+A*N^2
    let K2:=N*A^2+A*N*A+A^2*N
    let α:=2*b-1
    let β:=b+ε-1
    ((2:K) • N^3+α • N^2) v=0∧
    ((2:K) • K1+α • M1) v+(N^3+β • N^2) w=0∧
    ((2:K) • K2+α • A^2) v+(K1+β • M1) w=0∧
    (2:K) • ((A^3) v)+(K2+β • A^2) w=0:=by
  dsimp
  let N:=T-b • 1
  let M1:=N*A+A*N
  let K1:=N^2*A+N*A*N+A*N^2
  let K2:=N*A^2+A*N*A+A^2*N
  let α:=2*b-1
  let β:=b+ε-1
  have hq(u:K):quad (T+u • A) p1 p0=(N+u • A)^2:=by
    have hh:=congrArg (aeval (T+u • A)) hTail
    simp [tail,quad,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,N,sub_add_eq_add_sub] at hh
    have hs:T+u • A-b • (1:E)=N+u • A:=by dsimp [N];abel
    rw [hs] at hh
    simpa [quad,smul_add] using hh
  have he(u:K):sourceValue T A ε p1 p0 v w u=
    ((2:K) • N^3+α • N^2) v+
      u • (((2:K) • K1+α • M1) v+(N^3+β • N^2) w)+
      u^2 • (((2:K) • K2+α • A^2) v+(K1+β • M1) w)+
      u^3 • ((2:K) • ((A^3) v)+(K2+β • A^2) w):=by
    unfold sourceValue
    rw [hq]
    have hT:T=N+b • 1:=by simp [N]
    rw [hT]
    have hz:A (A (A w))=0:=by simpa [pow_succ,Module.End.mul_apply] using hA3
    simp [N,M1,K1,K2,α,β,pow_succ,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_add,map_sub,
      map_smul,smul_add,smul_sub,smul_smul,hz] <;> module
  exact cubic_coeffs_five (((2:K) • N^3+α • N^2) v)
    (((2:K) • K1+α • M1) v+(N^3+β • N^2) w)
    (((2:K) • K2+α • A^2) v+(K1+β • M1) w)
    ((2:K) • ((A^3) v)+(K2+β • A^2) w)
    hTwo hFive (fun u hu=>(he u).symm.trans (h u hu))
#print axioms repeat_source_coeffs_five
end P10NativeGuardRepeatedIntegration

namespace P10NativeGuardRepeatedResult
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardScalarPolys P10NativeGuardRepeatedIntegration
open P10NativeGuardRepeatedEps P10NativeGuardRepeatedHalf P10NativeGuardCornerPencil
open P10NativeGuardWordFinish
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem repeated_guards_five(T A:E)(v w:W)(ε b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)(hP:(qpoly T A p1 p0)^2=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0)
    (hGen:Generated A T (trueSeedV T A v w ε) (trueSeedW A v w ε)):
    BothGuards A T w:=by
  let N:=T-b • 1
  let H:=pencil N A
  let d:=2*ε-1
  let c:K:=(b-ε)*(2*b-1)
  let s:K:=4*b-2*ε-1
  have h4:(pencil N A)^4=0:=repeated_H4 T A b p1 p0 hTail hP
  have hF':H^2*(c • 1+s • C N+(s+d) • (C A*X))=0:=by
    have hh:=repeated_F1 T A ε b p1 p0 hTail hP hF
    change H^2*(c • 1+s • C N+(s+2*ε-1) • (C A*X))=0 at hh
    have he:s+2*ε-1=s+d:=by dsimp [d];ring
    rw [he] at hh
    exact hh
  have hT:T=N+b • 1:=by dsimp [N];abel
  have hs:BothGuards A N w:=by
    by_cases hc:c=0
    · have hcb:(b-ε)*(2*b-1)=0:=hc
      rcases mul_eq_zero.mp hcb with hb|hb
      · have hb':b=ε:=sub_eq_zero.mp hb
        have hsd:s=d:=by dsimp [s,d];rw [hb'];ring
        have hF0:H^2*(C N+(2:K) • (C A*X))=0:=by
          rw [hc,hsd,zero_smul,zero_add] at hF'
          have he:d • (C N+(2:K) • (C A*X))=d • C N+(d+d) • (C A*X):=by
            rw [smul_add,smul_smul]; have hd2:d*2=d+d:=by ring
            rw [hd2]
          rw [←he,mul_smul_comm] at hF'
          exact cancel_scalar d hd _ hF'
        obtain ⟨hn3,ha3,hR1,hR2,ha2n2,ha2na,hn2a2,hn2an,hk1,hk2⟩:=
          epsilon_coefficients N A hTwo h4 hF0
        obtain ⟨hy0,hy1,hy2,hy3⟩:=repeat_source_coeffs_five T A v w ε b p1 p0
          hTail hTwo hFive hA3 hSource
        change ((2:K) • (N*A^2+A*N*A+A^2*N)+(2*b-1) • A^2) v+
          ((N^2*A+N*A*N+A*N^2)+(b+ε-1) • (N*A+A*N)) w=0 at hy2
        change (2:K) • ((A^3) v)+(N*A^2+A*N*A+A^2*N+(b+ε-1) • A^2) w=0 at hy3
        have hα:2*b-1=d:=by rw [hb']
        have hβ:b+ε-1=d:=by rw [hb'];dsimp [d];ring
        have hy2':(A^2*N+d • A^2) v-(N^2*A) w+d • ((N*A+A*N) w)=0:=by
          rw [hα,hβ,hk2,hk1] at hy2
          simpa only [LinearMap.add_apply,LinearMap.neg_apply,LinearMap.smul_apply,Module.End.mul_apply,sub_eq_add_neg,add_assoc] using hy2
        have hy3':(A^2*N+(2*d) • A^2) w=0:=by
          rw [ha3,LinearMap.zero_apply,smul_zero,zero_add,hβ] at hy3
          have he:=congrArg (fun z:W=>(2:K) • z) hy3
          rw [←LinearMap.smul_apply,smul_add,hk2,smul_smul] at he
          simpa using he
        obtain ⟨ho,hw⟩:=repeated_epsilon_gaps A N v w d hd hTwo
          hn3 ha3 hR1 hR2 ha2n2 ha2na hn2a2 hn2an hy2' hy3'
        exact guards_of_gaps A N w ho hw
      · have hb':b=(1/2:K):=by
          apply (mul_left_cancel₀ hTwo)
          have hh:(2:K)*(1/2)=1:=by field_simp
          rw [hh];exact sub_eq_zero.mp hb
        have hsd:s=-d:=by dsimp [s,d];rw [hb'];field_simp [hTwo] <;> ring
        have hF0:H^2*C N=0:=by
          rw [hc,hsd,zero_smul,zero_add,neg_add_cancel,zero_smul,add_zero,
            mul_smul_comm] at hF'
          exact cancel_scalar (-d) (neg_ne_zero.mpr hd) _ hF'
        obtain ⟨hR,hk1,hk2⟩:=half_coefficients N A h4 hF0
        obtain ⟨hy0,hy1,hy2,hy3⟩:=repeat_source_coeffs_five T A v w ε b p1 p0
          hTail hTwo hFive hA3 hSource
        change ((2:K) • (N*A^2+A*N*A+A^2*N)+(2*b-1) • A^2) v+
          ((N^2*A+N*A*N+A*N^2)+(b+ε-1) • (N*A+A*N)) w=0 at hy2
        change (2:K) • ((A^3) v)+(N*A^2+A*N*A+A^2*N+(b+ε-1) • A^2) w=0 at hy3
        change ((2:K) • (N^2*A+N*A*N+A*N^2)+(2*b-1) • (N*A+A*N)) v+
          (N^3+(b+ε-1) • N^2) w=0 at hy1
        have hα:2*b-1=0:=hb
        have hβ:b+ε-1=d/2:=by rw [hb'];dsimp [d];field_simp [hTwo] <;> ring
        have hy1':(2:K) • ((N^2*A) v)+(d/2) • ((N^2) w)=0:=by
          rw [hα,zero_smul,add_zero,hk1,hR.n3,zero_add,hβ] at hy1
          simpa [LinearMap.smul_apply] using hy1
        have hy2':(2:K) • ((N*A^2+A*N*A) v)+(N^2*A) w+
          (d/2) • ((N*A+A*N) w)=0:=by
          rw [hα,zero_smul,add_zero,hk1,hk2,hβ] at hy2
          simpa only [LinearMap.smul_apply,LinearMap.add_apply,Module.End.mul_apply,add_assoc] using hy2
        have hy3':(2:K) • ((A^3) v)+(N*A^2+A*N*A) w+(d/2) • ((A^2) w)=0:=by
          rw [hk2,hβ] at hy3
          simpa [LinearMap.smul_apply,LinearMap.add_apply,add_assoc] using hy3
        have hGen':Generated A N ((2:K) • N v+N w+(d/2) • w+(2:K) • A v+A w)
            (d^2 • w+(4*d) • A v+(2*d) • A w):=by
          have he:trueSeedV T A v w ε=(2:K) • N v+N w+(d/2) • w+(2:K) • A v+A w:=by
            have hTv:T v=N v+b • v:=by
              have h:=congrArg (fun f:E=>f v) hT
              simpa only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply] using h
            have hTw:T w=N w+b • w:=by
              have h:=congrArg (fun f:E=>f w) hT
              simpa only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply] using h
            have h2b:2*b=1:=sub_eq_zero.mp hb
            rw [trueSeedV,hTv,hTw,smul_add,smul_smul,h2b,one_smul,add_sub_cancel_right]
            calc
              _=(2:K) • N v+N w+(b+ε-1) • w+(2:K) • A v+A w:=by module
              _=_:=by rw [hβ]
          have hh:=shift_generation A T b _ _ hGen
          rw [he] at hh
          exact hh
        obtain ⟨ho,hw⟩:=repeated_half_length_three A N v w d hd hTwo hR hGen' hy1' hy2' hy3'
        exact length_three_guards A N w ho hw
    · have hH2:=nonzero_cross_H2 N A c s (s+d) hc h4 hF'
      have he:qpoly N A (0:K) (0:K)=0:=by simpa only [qpoly,zero_smul,add_zero] using hH2
      obtain ⟨ho,hw⟩:=P10NativeGuardPencilCases.zero_P_gaps N A (0:K) (0:K) w he
      exact guards_of_gaps A N w ho hw
  rw [hT]
  exact guard_scalar_shift A N w b hs
#print axioms repeated_guards_five
end P10NativeGuardRepeatedResult

namespace P10NativeGuardDistinctResult
open Polynomial P10NativeGuardScalarPolys P10NativeGuardDistinctFrame
open P10NativeGuardDistinctPaths P10NativeGuardPencilCases P10NativeGuardPencilTransport
open P10NativeGuardRepeatedEps P10NativeGuardGenericCoefficients P10NativeGuardFormalChart
open P10NativeGuardWordFinish RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem distinct_local_five(T A:E)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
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
  obtain ⟨h0,h1,h2,h3,h4⟩:=operator_coeffs_generic_five T A ε p1 p0 hTwo hFive hOp
  have he:(2:K) • (T*A+A*T-A)=(2:K) • (C1 T A p1-(p1+1) • A):=by
    unfold C1;module
  have hc0:C1 T A p1*((2:K) • (T*A+A*T-A))=0:=by
    rw [he,mul_smul_comm,mul_sub,←pow_two,hC2,mul_smul_comm,hc,smul_zero,sub_self,smul_zero]
  change A^2*cross0 T ε+C1 T A p1*((2:K) • (T*A+A*T-A))+
    quad T p1 p0*((2:K) • A^2)=0 at h2
  rw [hc0,mul_smul_comm,hPA2,smul_zero,add_zero,add_zero] at h2
  exact ⟨hp,hc,ha,hP2,h0,h2⟩
#print axioms distinct_local_five
end P10NativeGuardDistinctResult

namespace P10NativeGuardDistinctResult
open Polynomial P10NativeGuardScalarPolys P10NativeGuardDistinctFrame
open P10NativeGuardDistinctPaths P10NativeGuardPencilCases P10NativeGuardPencilTransport
open P10NativeGuardRepeatedEps P10NativeGuardGenericCoefficients P10NativeGuardFormalChart
open P10NativeGuardWordFinish RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem distinct_guards_five(T A:E)(v w:W)(ε p1 p0 r s:K)
    (hTail:tail p1 p0=(X-C r)*(X-C s))(hrs:r≠s)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)(hP:(qpoly T A p1 p0)^2=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    BothGuards A T w:=by
  have hPA:=distinct_formal_PA T A ε p1 p0 r s hd hrs hTail hP hF
  obtain ⟨hp,hC,hA,hA2P,hPC,hAC⟩:=distinct_local_five T A ε p1 p0 hTwo hFive hP hPA hOp
  have hp1:p1=-(r+s):=by
    have hh:=congrArg (fun p:K[X]=>p.coeff 1) hTail
    simp [tail,Polynomial.mul_coeff_one,Polynomial.coeff_mul_C,Polynomial.coeff_one] at hh
    linear_combination (norm:=ring) hh
  have hp0:quad T p1 p0=pairTail T r s:=by
    have hh:=congrArg (aeval T) hTail
    simpa [tail,quad,pairTail,Polynomial.aeval_C,Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one,smul_mul_assoc] using hh
  have hP0:(pairTail T r s)^2=0:=by
    have hh: (quad T p1 p0)^2=0:=(P2_coefficients T A p1 p0 hP).1
    simpa [hp0] using hh
  have hPA0:pairTail T r s*A=0:=by simpa [hp0] using hp
  obtain ⟨F⟩:=root_frame T A r s hrs hP0 hPA0
  obtain ⟨hJr,hJs⟩:=frame_Jkill T A r s F hrs (by simpa [hp0] using hA2P)
  obtain ⟨hcR,hcS⟩:=C1_kill_projected T A p1 p0 r s F hrs hp hC
  have hr:=same_path_zero T A F.R p1 r s hrs hp1 F.r_comm F.rA hcR
  have hs:=same_path_zero T A F.S p1 s r hrs.symm (by simpa [add_comm] using hp1) F.s_comm F.sA hcS
  have hTA:=frame_TA T A r s F
  have hTAs:T*A=s • (F.S*A)+r • (F.R*A):=by rw [add_comm,hTA]
  have hACR:=AC1_on_root T A F.R F.S F.R F.Jr p1 r s hp1 F.split hTA F.rt hJr
  have hACS:=AC1_on_root T A F.S F.R F.S F.Js p1 s r (by simpa [add_comm] using hp1)
    (by rw [add_comm,F.split]) hTAs F.st hJs
  have hJrR:A*F.R*A*F.Jr=0∧A*F.S*A*F.Jr=0:=by
    constructor
    all_goals
      ext x
      have hh:(A^2) (F.Jr x)=0:=by change (A^2*F.Jr) x=0;rw [hJr,LinearMap.zero_apply]
      have hp:=pairs_separate A F.R F.S F.split hr hs (F.Jr x) hh
      first | simpa [Module.End.mul_apply,mul_assoc] using hp.1 | simpa [Module.End.mul_apply,mul_assoc] using hp.2
  have hJsS:A*F.R*A*F.Js=0∧A*F.S*A*F.Js=0:=by
    constructor
    all_goals
      ext x
      have hh:(A^2) (F.Js x)=0:=by change (A^2*F.Js) x=0;rw [hJs,LinearMap.zero_apply]
      have hp:=pairs_separate A F.R F.S F.split hr hs (F.Js x) hh
      first | simpa [Module.End.mul_apply,mul_assoc] using hp.1 | simpa [Module.End.mul_apply,mul_assoc] using hp.2
  have hACJr:A*C1 T A p1*F.Jr=0:=by
    have he:=AC1_on_root T A F.R F.S F.Jr 0 p1 r s hp1 F.split hTA
      (by simpa using F.rj) (by simp)
    rw [he,hJrR.1,smul_zero]
  have hACJs:A*C1 T A p1*F.Js=0:=by
    have he:=AC1_on_root T A F.S F.R F.Js 0 p1 s r (by simpa [add_comm] using hp1)
      (by rw [add_comm,F.split]) hTAs (by simpa using F.sj) (by simp)
    rw [he,hJsS.2,smul_zero]
  obtain ⟨hy0,hy1,hy2,hy3⟩:=source_coeffs_generic_five T A ε p1 p0 v w hA3 hTwo hFive hSource
  have hY2:(A*C1 T A p1) ((T+(ε-1) • 1) w)=0:=by
    change quad T p1 p0 (A w)+C1 T A p1 ((2:K) • A v+T w+(ε-1) • w)+
      (A^2) ((2:K) • T v-v)=0 at hy2
    have hpv:quad T p1 p0 (A w)=0:=by change (quad T p1 p0*A) w=0;rw [hp,LinearMap.zero_apply]
    have hcv:C1 T A p1 (A v)=0:=by change (C1 T A p1*A) v=0;rw [hC,LinearMap.zero_apply]
    have ha:∀x:W,A ((A^2) x)=0:=by intro x;change (A*A^2) x=0;rw [show A*A^2=A^3 by noncomm_ring,hA,LinearMap.zero_apply]
    simp only [hpv,map_add,map_smul,hcv,smul_zero,zero_add] at hy2
    have he:=congrArg (fun z:W=>A z) hy2
    simp only [map_add,map_sub,map_smul,map_zero,ha,smul_zero,sub_self,add_zero] at he
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul] using he
  have hY3:(A^2) ((T+(ε-1) • 1) w)=0:=by
    change C1 T A p1 (A w)+(A^2) ((2:K) • A v+T w+(ε-1) • w)=0 at hy3
    have hcw:C1 T A p1 (A w)=0:=by change (C1 T A p1*A) w=0;rw [hC,LinearMap.zero_apply]
    have hav:(A^2) (A v)=0:=by change (A^2*A) v=0;rw [←pow_succ,hA,LinearMap.zero_apply]
    simpa only [map_add,map_smul,hcw,hav,smul_zero,zero_add,LinearMap.add_apply,
      LinearMap.smul_apply,Module.End.one_apply] using hy3
  let ar:=r+ε-1
  let as:=s+ε-1
  have hTot:T+(ε-1) • 1=ar • F.R+as • F.S+F.Jr+F.Js:=by
    calc
      _=(r • F.R+s • F.S+F.Jr+F.Js)+(ε-1) • (F.R+F.S):=
        congrArg₂ (fun X Y:E=>X+(ε-1) • Y) (frame_total T A r s F) F.split.symm
      _=_:=by dsimp [ar,as];simp only [smul_add,add_smul,sub_smul];module
  have hy2':ar • ((A*F.R*A*F.R) w)-as • ((A*F.S*A*F.S) w)=0:=by
    rw [←Module.End.mul_apply,hTot,mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,
      hACR,hACS,hACJr,hACJs,add_zero,add_zero,smul_smul,smul_smul] at hY2
    have hh:(r-s) • (ar • ((A*F.R*A*F.R) w)-as • ((A*F.S*A*F.S) w))=0:=by
      simp [LinearMap.add_apply,LinearMap.smul_apply,smul_sub,smul_smul] at hY2 ⊢
      linear_combination (norm:=module) hY2
    exact cancel_scalar _ (sub_ne_zero.mpr hrs) _ hh
  have hy3':ar • ((A^2*F.R) w)+as • ((A^2*F.S) w)=0:=by
    rw [←Module.End.mul_apply,hTot,mul_add,mul_add,mul_add,mul_smul_comm,mul_smul_comm,
      hJr,hJs,add_zero,add_zero] at hY3
    simpa [LinearMap.add_apply,LinearMap.smul_apply] using hY3
  have hPC0:pairTail T r s*cross0 T ε=0:=by simpa [hp0] using hPC
  have hExR:ar=0→(A^2*F.R) w=0:=by
    intro h
    rw [exceptional_R T A ε r s F hrs hd hPC0 hAC h,LinearMap.zero_apply]
  -- Swap the frame, with the exact same r/s-labelled nil relations.
  let Fs:Frame T A s r:=
    ⟨F.S,F.R,F.Js,F.Jr,by rw [add_comm,F.split],F.s_comm,F.r_comm,
      F.st,F.rt,F.sj,F.rj,F.sA,F.rA,
      by rw [pairTail,(scalar_factor_commute T s r).eq];exact F.ps,
      by rw [pairTail,(scalar_factor_commute T s r).eq];exact F.pr⟩
  have hPC0s:pairTail T s r*cross0 T ε=0:=by
    rw [pairTail,(scalar_factor_commute T s r).eq]
    exact hPC0
  have hExS:as=0→(A^2*F.S) w=0:=by
    intro h
    have hh:=exceptional_R T A ε s r Fs hrs.symm hd hPC0s hAC h
    change A^2*F.S=0 at hh
    rw [hh,LinearMap.zero_apply]
  obtain ⟨hRR,hRS,hSR,hSS⟩:=seed_four_paths A F.R F.S w ar as F.split hr hs hy2' hy3' hExR hExS
  have hRpow:=root_power_seed T F.R F.S F.Jr F.Js (A*F.R*A) r s w F.split
    F.rt F.st F.rj F.sj hRR hRS
    (by rw [hJrR.1,LinearMap.zero_apply]) (by rw [hJsS.1,LinearMap.zero_apply])
  have hSpow:=root_power_seed T F.R F.S F.Jr F.Js (A*F.S*A) r s w F.split
    F.rt F.st F.rj F.sj hSR hSS
    (by rw [hJrR.2,LinearMap.zero_apply]) (by rw [hJsS.2,LinearMap.zero_apply])
  apply guards_of_gaps A T w (three_gaps A T F.R F.S r s F.split F.rA F.sA hr hs hA)
  intro i j
  have he:A*T^i*A*T^j=A*(T^i*A)*T^j:=by noncomm_ring
  rw [he,split_T_powers A T F.R F.S r s F.split F.rA F.sA i,
    mul_add,mul_smul_comm,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc]
  simp [←mul_assoc,LinearMap.add_apply,LinearMap.smul_apply,hRpow j,hSpow j]
#print axioms distinct_guards_five
end P10NativeGuardDistinctResult
