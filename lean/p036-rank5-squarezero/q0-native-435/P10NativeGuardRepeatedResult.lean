import P10NativeGuardRepeatedPrelude
import P10NativeGuardPencilCases

/-! UNCOMPILED complete repeated-root consumer: all coefficients are
derived from F1/F2/F3 and actual monogenicity, then the two ring cores
are called. No old 293-module theorem is an assumed premise. -/
noncomputable section
namespace P10NativeGuardRepeatedResult
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardScalarPolys P10NativeGuardRepeatedIntegration
open P10NativeGuardRepeatedEps P10NativeGuardRepeatedHalf P10NativeGuardCornerPencil
open P10NativeGuardWordFinish
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

set_option maxHeartbeats 300000 in
/-- All repeated-root cases, over the genuine original field. -/
theorem repeated_guards(T A:E)(v w:W)(ε b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hd:2*ε-1≠0)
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
        obtain ⟨hy0,hy1,hy2,hy3⟩:=repeat_source_coeffs T A v w ε b p1 p0
          hTail hTwo hThree hA3 hSource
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
        obtain ⟨hy0,hy1,hy2,hy3⟩:=repeat_source_coeffs T A v w ε b p1 p0
          hTail hTwo hThree hA3 hSource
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

#print axioms epsilon_coefficients
#print axioms half_coefficients
#print axioms repeated_guards
end P10NativeGuardRepeatedResult
