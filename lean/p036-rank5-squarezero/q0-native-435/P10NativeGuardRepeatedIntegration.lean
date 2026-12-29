import P10NativeGuardPencilCases
import P10NativeGuardRepeatedHalf

/-! UNCOMPILED repeated-root integration. Derives the exact local
coefficient premises consumed by the two small ring proof cores.
No old integer certificate or nilpotent classification. -/
noncomputable section
namespace P10NativeGuardRepeatedIntegration
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardFormalValues P10NativeGuardScalarPolys P10NativeGuardPencilCases
open P10NativeGuardRepeatedEps P10NativeGuardRepeatedHalf
open RankFiveQ1IdempotentSourceQuartic P10NativeGuardCoefficients
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem pencil_shift(T A:E)(b:K):
    pencil T A-b • 1=pencil (T-b • 1) A:=by
  have hC:C (b • (1:E))=b • (1:E[X]):=by
    rw [P10NativeGuardPolyValues.smul_polynomial_C,mul_one,Algebra.algebraMap_eq_smul_one]
  unfold pencil
  rw [map_sub,hC]
  abel

theorem repeated_P_eq(T A:E)(b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2):
    qpoly T A p1 p0=(pencil (T-b • 1) A)^2:=by
  have hp:=congrArg (aeval (pencil T A)) hTail
  rw [tail_aeval,map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one,pencil_shift] at hp
  exact hp

/-- Exact repeated-root factorization on the original field. -/
theorem repeated_H4(T A:E)(b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2)
    (hP:(qpoly T A p1 p0)^2=0):
    (pencil (T-b • 1) A)^4=0:=by
  rw [repeated_P_eq T A b p1 p0 hTail,←pow_mul] at hP
  exact hP

set_option maxHeartbeats 800000 in
theorem repeated_F1(T A:E)(ε b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2)
    (hP:(qpoly T A p1 p0)^2=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0):
    let N:=T-b • 1
    let H:=pencil N A
    let c:K:=(b-ε)*(2*b-1)
    let s:K:=4*b-2*ε-1
    H^2*(c • 1+s • C N+(s+2*ε-1) • (C A*X))=0:=by
  dsimp
  let N:=T-b • 1
  let H:=pencil N A
  let D:=pencil T A
  let c:K:=(b-ε)*(2*b-1)
  let s:K:=4*b-2*ε-1
  have hH4:=repeated_H4 T A b p1 p0 hTail hP
  have hD:D=H+b • 1:=by
    have hh:D-b • 1=H:=pencil_shift T A b
    rw [←hh];abel
  have hQ:qpoly T A p1 p0=H^2:=repeated_P_eq T A b p1 p0 hTail
  rw [hQ] at hF
  have he:opcol T A ε=c • 1+s • C N+(s+2*ε-1) • (C A*X)+(2:K) • H^2:=by
    unfold opcol
    rw [show pencil T A=D from rfl,hD]
    dsimp [c,s,H,pencil]
    simp only [mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_sub,smul_smul,one_mul,mul_one,pow_two]
    module
  rw [he,mul_add,mul_smul_comm,←pow_add,hH4,smul_zero,add_zero] at hF
  exact hF

/-- Coefficients of H²,H³ in the shifted pencil. -/
theorem H2_coeffs(N A:E):
    let H:=pencil N A
    (H^2).coeff 0=N^2∧(H^2).coeff 1=N*A+A*N∧(H^2).coeff 2=A^2:=by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp [pencil,pow_two,Polynomial.mul_coeff_zero]
  · simp [pencil,pow_two,Polynomial.mul_coeff_one,Polynomial.coeff_C_mul_X]
  · rw [pow_two]
    change ((pencil N A)*(pencil N A)).coeff (1+1)=A^2
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (pencil_deg N A) (pencil_deg N A)]
    simp [pencil,Polynomial.coeff_C_mul_X,pow_two]

theorem H3_coeffs(N A:E):
    let H:=pencil N A
    (H^3).coeff 0=N^3∧
    (H^3).coeff 1=N^2*A+N*A*N+A*N^2∧
    (H^3).coeff 2=N*A^2+A*N*A+A^2*N∧(H^3).coeff 3=A^3:=by
  dsimp
  obtain ⟨h0,h1,h2⟩:=H2_coeffs N A
  refine ⟨?_,?_,?_,?_⟩
  · rw [pow_succ,Polynomial.mul_coeff_zero,h0]
    simp [pencil,pow_succ]
  · rw [pow_succ,Polynomial.mul_coeff_one,h0,h1]
    simp [pencil,Polynomial.coeff_C_mul_X,add_mul] <;> noncomm_ring
  · rw [pow_succ,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>((pencil N A)^2).coeff i*(pencil N A).coeff j) 2]
    have hc0:(pencil N A).coeff 0=N:=by simp [pencil]
    have hc1:(pencil N A).coeff 1=A:=by simp [pencil]
    have hdeg:=pencil_deg N A
    have hc2:(pencil N A).coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,h0,h1,h2,hc0,hc1,hc2,mul_zero,zero_add]
    noncomm_ring
  · rw [pow_succ]
    change ((pencil N A)^2*(pencil N A)).coeff (2+1)=A^3
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le
      (by rw [pow_two];exact ndmul _ _ 1 1 (pencil_deg N A) (pencil_deg N A))
      (pencil_deg N A),h2]
    simp [pencil,Polynomial.coeff_C_mul_X,pow_succ]

/-- Shifted exact source equations; alpha=2b−1, beta=b+epsilon−1.
The degree-four term is the original weight-zero A³ w=0. -/
theorem repeat_source_coeffs(T A:E)(v w:W)(ε b p1 p0:K)
    (hTail:tail p1 p0=(X-C b)^2)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hA3:(A^3) w=0)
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
  exact cubic_coeffs (((2:K) • N^3+α • N^2) v)
    (((2:K) • K1+α • M1) v+(N^3+β • N^2) w)
    (((2:K) • K2+α • A^2) v+(K1+β • M1) w)
    ((2:K) • ((A^3) v)+(K2+β • A^2) w)
    hTwo hThree (fun u hu=>(he u).symm.trans (h u hu))

/-- Nilpotent-geometric cancellation for the nonzero-cross repeated
branch, in the native endomorphism ring. -/
theorem nil_constant_cancel(N:E)(c s:K)(hc:c≠0)(hN4:N^4=0)(x:E)
    (h:x*(c • 1+s • N)=0):x=0:=by
  let R:E:=(-s/c) • N
  have hR:R^4=0:=by
    dsimp [R]
    rw [smul_pow,hN4,smul_zero]
  have hL:c • (1-R)=c • 1+s • N:=by
    dsimp [R]
    simp [smul_sub,smul_smul]
    have he:c*(-s/c)= -s:=by field_simp
    rw [he,neg_smul,sub_neg_eq_add]
  have hx:x*(1-R)=0:=by
    rw [←hL,mul_smul_comm] at h
    exact cancel_scalar c hc _ h
  have hi:(1-R)*(1+R+R^2+R^3)=1:=by
    calc
      _=1-R^4:=by noncomm_ring
      _=1:=by rw [hR,sub_zero]
  calc
    x=x*1:=by rw [mul_one]
    _=x*((1-R)*(1+R+R^2+R^3)):=by rw [hi]
    _=0:=by rw [←mul_assoc,hx,zero_mul]

theorem nonzero_cross_H2(N A:E)(c s k:K)(hc:c≠0)
    (h4:(pencil N A)^4=0)
    (hF:(pencil N A)^2*(c • 1+s • C N+k • (C A*X))=0):
    (pencil N A)^2=0:=by
  let H:=pencil N A
  let L:=c • (1:E[X])+s • C N+k • (C A*X)
  have hN4:N^4=0:=by
    have hh:=congrArg (fun p:E[X]=>p.coeff 0) h4
    simpa [pencil,pow_succ,Polynomial.mul_coeff_zero] using hh
  have hL:L.coeff 0=c • (1:E)+s • N:=by simp [L,Polynomial.coeff_smul]
  apply formal_zero_of_generation (H^2) {L}
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hF
  · intro n hn
    have hh:=hn L (by simp)
    rw [hL] at hh
    exact nil_constant_cancel N c s hc hN4 _ hh

/-- Repeated epsilon and repeated half operator consequences directly
from the reduced formal identity. -/
theorem epsilon_formal(N A:E)(h4:(pencil N A)^4=0)
    (hF:(pencil N A)^2*(C N+(2:K) • (C A*X))=0):
    (pencil N A)^3*C N=0∧(pencil N A)^3*C A=0:=by
  let H:=pencil N A
  have he:C N+(2:K) • (C A*X)=(2:K) • H-C N:=by
    dsimp [H,pencil];module
  rw [he,mul_sub,mul_smul_comm,←pow_succ] at hF
  have hn:H^3*C N=0:=by
    calc
      _=H*(H^2*C N):=by noncomm_ring
      _=H*((2:K) • H^3):=by
        have hh:=sub_eq_zero.mp hF
        rw [←hh]
      _=0:=by rw [mul_smul_comm,←pow_succ',h4,smul_zero]
  have ha:H^3*C A*X=0:=by
    calc
      _=H^3*(H-C N):=by dsimp [H,pencil];noncomm_ring
      _=0:=by rw [mul_sub,←pow_succ,h4,hn,sub_self]
  exact ⟨hn,cancel_X _ ha⟩

theorem half_formal(N A:E)(h4:(pencil N A)^4=0)
    (hF:(pencil N A)^2*C N=0):
    (pencil N A)^3*C A=0:=by
  let H:=pencil N A
  have hn:H^3*C N=0:=by
    calc
      _=H*(H^2*C N):=by noncomm_ring
      _=0:=by rw [hF,mul_zero]
  apply cancel_X
  calc
    _=H^3*(H-C N):=by dsimp [H,pencil];noncomm_ring
    _=0:=by rw [mul_sub,←pow_succ,h4,hn,sub_self]

#print axioms repeat_source_coeffs
#print axioms nonzero_cross_H2
#print axioms epsilon_formal
#print axioms half_formal
end P10NativeGuardRepeatedIntegration
