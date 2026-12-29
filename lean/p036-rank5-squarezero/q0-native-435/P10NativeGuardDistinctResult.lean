import P10NativeGuardDistinctPrelude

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

set_option maxHeartbeats 1500000 in
/-- The two projected source equations and all inserted T-powers. -/
theorem distinct_guards(T A:E)(v w:W)(ε p1 p0 r s:K)
    (hTail:tail p1 p0=(X-C r)*(X-C s))(hrs:r≠s)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)(hP:(qpoly T A p1 p0)^2=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    BothGuards A T w:=by
  have hPA:=distinct_formal_PA T A ε p1 p0 r s hd hrs hTail hP hF
  obtain ⟨hp,hC,hA,hA2P,hPC,hAC⟩:=distinct_local T A ε p1 p0 hTwo hThree hP hPA hOp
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
  obtain ⟨hy0,hy1,hy2,hy3⟩:=source_coeffs_generic T A ε p1 p0 v w hA3 hTwo hThree hSource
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

#print axioms distinct_local
#print axioms exceptional_R
#print axioms distinct_guards
end P10NativeGuardDistinctResult
