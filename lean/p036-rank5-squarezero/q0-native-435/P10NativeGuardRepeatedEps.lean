import P10NativeFeature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! UNCOMPILED. Direct repeated-root (b=epsilon, b≠1/2) algebra
using only the exact homogeneous operator/source coefficients.
This bypasses all old repeated-root certificate shards. -/
noncomputable section
namespace P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem cancel_scalar{X:Type*}[AddCommGroup X][Module K X]
    (a:K)(ha:a≠0)(x:X)(h:a • x=0):x=0:=by
  have hh:=congrArg (fun z:X=>a⁻¹ • z) h
  simpa [smul_smul,inv_mul_cancel₀ ha] using hh

theorem pow_zero_ge_three(N:E)(h:N^3=0)(j:Nat)(hj:3≤j):N^j=0:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hj
  rw [pow_add,h,zero_mul]

/-- A compact ring core. The visible equalities are precisely the
coefficients of H²(N+2uA), H³N, H³A, plus the two source rows. -/
theorem repeated_epsilon_gaps(A N:E)(v w:W)(d:K)(hd:d≠0)(hTwo:(2:K)≠0)
    (hN3:N^3=0)(hA3:A^3=0)
    (hR1:N*A*N+A*N^2+(2:K) • (N^2*A)=0)
    (hR2:A^2*N+(2:K) • (N*A^2)+(2:K) • (A*N*A)=0)
    (hA2N2:A^2*N^2=0)(hA2NA:A^2*N*A=0)
    (hN2A2:N^2*A^2=0)(hN2AN:N^2*A*N=0)
    (hY2:(A^2*N+d • A^2) v-(N^2*A) w+d • ((N*A+A*N) w)=0)
    (hY3:(A^2*N+(2*d) • A^2) w=0):
    (∀i j:Nat,A*N^i*A*N^j*A=0) ∧
    (∀i j:Nat,(A*N^i*A*N^j) w=0):=by
  have hhalf:(1/2:K)*2=1:=by field_simp [hTwo]
  have hANA:A*N*A=-(N*A^2)-(1/2:K) • (A^2*N):=by
    have h0:(2:K) • (A*N*A)=-(A^2*N)-(2:K) • (N*A^2):=by
      linear_combination (norm:=module) hR2
    have h1:=congrArg (fun z:E=>(1/2:K) • z) h0
    simp only [smul_sub,smul_neg,smul_smul,hhalf,one_smul] at h1
    linear_combination (norm:=module) h1
  have hANA2:A*N*A^2=0:=by
    have h0:=congrArg (fun z:E=>A*z) hR2
    have he:A*(A^2*N)=A^3*N:=by noncomm_ring
    have he':A*(A*N*A)=A^2*N*A:=by noncomm_ring
    have he'':A*(N*A^2)=A*N*A^2:=by noncomm_ring
    have h1:(2:K) • (A*N*A^2)=0:=by
      rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,he,he',he'',
        hA3,hA2NA,zero_mul,smul_zero,zero_add,add_zero,mul_zero] at h0
      exact h0
    exact cancel_scalar 2 hTwo _ h1
  have hAN2A:A*N^2*A=(1/2:K) • (N*A^2*N):=by
    have h1:=congrArg (fun z:E=>A*z) hR1
    have h2':A*N*A*N=-(N*A^2*N):=by
      calc
        A*N*A*N=(-(N*A^2)-(1/2:K) • (A^2*N))*N:=by rw [hANA]
        _=-(N*A^2*N):=by
          simp [sub_mul,neg_mul,smul_mul_assoc,mul_assoc,←pow_two,hA2N2]
    have h3:(2:K) • (A*N^2*A)=N*A^2*N:=by
      have he:A*(N*A*N)=A*N*A*N:=by noncomm_ring
      have he':A*(A*N^2)=A^2*N^2:=by noncomm_ring
      have he'':A*(N^2*A)=A*N^2*A:=by noncomm_ring
      rw [mul_add,mul_add,mul_smul_comm,he,he',he'',h2',hA2N2,add_zero,mul_zero] at h1
      exact (show N*A^2*N=(2:K) • (A*N^2*A) from neg_add_eq_zero.mp h1).symm
    have h4:=congrArg (fun z:E=>(1/2:K) • z) h3
    simpa only [smul_smul,hhalf,one_smul] using h4
  have hAwN:(A^2*N) w=-(2*d) • ((A^2) w):=by
    simp only [LinearMap.add_apply,LinearMap.smul_apply] at hY3
    linear_combination (norm:=module) hY3
  have hAw:(A^2) w=0:=by
    let z:W:=(A^2) w
    have hTerm1:A ((A^2*N+d • A^2) v)=0:=by
      have he:A*(A^2*N+d • A^2)=0:=by
        rw [mul_add,mul_smul_comm]
        have h1:A*(A^2*N)=A^3*N:=by noncomm_ring
        have h2:A*A^2=A^3:=by noncomm_ring
        rw [h1,h2,hA3,zero_mul,smul_zero,add_zero]
      change (A*(A^2*N+d • A^2)) v=0
      rw [he,LinearMap.zero_apply]
    have hc:(1/2:K)*(-(2*d))= -d:=by field_simp [hTwo]
    have hTerm2:A ((N^2*A) w)=(-d) • N z:=by
      change (A*(N^2*A)) w=_
      rw [←mul_assoc,hAN2A,LinearMap.smul_apply]
      have he:(N*A^2*N) w=-(2*d) • N z:=by
        rw [show N*A^2*N=N*(A^2*N) by noncomm_ring,Module.End.mul_apply,hAwN,map_smul]
      rw [he,smul_smul,hc]
    have hTerm3:A ((N*A+A*N) w)=-N z-d • z:=by
      have hc':(1:K)-(1/2)=1/2:=by field_simp [hTwo] <;> ring
      have he:A*(N*A+A*N)=-(N*A^2)+(1/2:K) • (A^2*N):=by
        rw [mul_add]
        have h1:A*(N*A)=A*N*A:=by noncomm_ring
        have h2:A*(A*N)=A^2*N:=by noncomm_ring
        rw [h1,h2,hANA]
        calc
          _=-(N*A^2)+((1:K)-(1/2)) • (A^2*N):=by rw [sub_smul,one_smul];abel
          _=_:=by rw [hc']
      change (A*(N*A+A*N)) w=_
      rw [he,LinearMap.add_apply,LinearMap.neg_apply,Module.End.mul_apply,LinearMap.smul_apply,hAwN,smul_smul,hc]
      change -N z+(-d) • z=-N z-d • z
      rw [neg_smul,sub_eq_add_neg]
    have h:=congrArg A hY2
    rw [map_zero,map_add,map_sub,map_smul,hTerm1,hTerm2,hTerm3] at h
    have he:0-(-d) • N z+d • (-N z-d • z)=(-d^2) • z:=by module
    rw [he] at h
    exact cancel_scalar (-d^2) (neg_ne_zero.mpr (pow_ne_zero 2 hd)) _ h
  have hwAN:(A^2*N) w=0:=by rw [hAwN,hAw,smul_zero]
  have hANAN:A*N*A*N=-(N*A^2*N):=by
    rw [hANA,sub_mul,neg_mul,smul_mul_assoc,show A^2*N*N=A^2*N^2 by noncomm_ring,hA2N2,smul_zero,sub_zero]
  have hANAN2:A*N*A*N^2=0:=by
    rw [show A*N*A*N^2=(A*N*A*N)*N by noncomm_ring,hANAN,neg_mul,
      show (N*A^2*N)*N=N*(A^2*N^2) by noncomm_ring,hA2N2,mul_zero,neg_zero]
  have hAN2AN:A*N^2*A*N=0:=by
    rw [hAN2A,smul_mul_assoc,show (N*A^2*N)*N=N*(A^2*N^2) by noncomm_ring,hA2N2,mul_zero,smul_zero]
  constructor
  · intro i j
    by_cases hi:3≤i
    · rw [pow_zero_ge_three N hN3 i hi];simp
    by_cases hj:3≤j
    · rw [pow_zero_ge_three N hN3 j hj];simp
    obtain rfl|rfl|rfl : i=0∨i=1∨i=2:=by omega
    all_goals obtain rfl|rfl|rfl : j=0∨j=1∨j=2:=by omega
    · simpa [pow_zero,pow_succ,mul_one] using hA3
    · simpa [pow_zero,pow_one,pow_two,mul_one] using hA2NA
    · calc
        _=(A^2*N^2)*A:=by noncomm_ring
        _=0:=by rw [hA2N2,zero_mul]
    · simpa [pow_zero,pow_one,pow_two,mul_one,mul_assoc] using hANA2
    · calc
        _=(A*N*A*N)*A:=by noncomm_ring
        _=0:=by rw [hANAN,neg_mul,show N*A^2*N*A=N*(A^2*N*A) by noncomm_ring,hA2NA,mul_zero,neg_zero]
    · calc
        _=(A*N*A*N^2)*A:=by noncomm_ring
        _=0:=by rw [hANAN2,zero_mul]
    · calc
        _=A*(N^2*A^2):=by noncomm_ring
        _=0:=by rw [hN2A2,mul_zero]
    · calc
        _=A*(N^2*A*N)*A:=by noncomm_ring
        _=0:=by rw [hN2AN,mul_zero,zero_mul]
    · calc
        _=A*(N^2*A*N)*N*A:=by noncomm_ring
        _=0:=by rw [hN2AN,mul_zero,zero_mul,zero_mul]
  · intro i j
    by_cases hi:3≤i
    · rw [pow_zero_ge_three N hN3 i hi];simp
    by_cases hj:3≤j
    · rw [pow_zero_ge_three N hN3 j hj];simp
    obtain rfl|rfl|rfl : i=0∨i=1∨i=2:=by omega
    all_goals obtain rfl|rfl|rfl : j=0∨j=1∨j=2:=by omega
    · simpa [pow_zero,pow_two,mul_one] using hAw
    · simpa [pow_zero,pow_one,pow_two,mul_one] using hwAN
    · have he:A*N^0*A*N^2=A^2*N^2:=by noncomm_ring
      rw [he,hA2N2,LinearMap.zero_apply]
    · have he:A*N^1*A*N^0=A*N*A:=by noncomm_ring
      rw [he,hANA]
      simp [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
        Module.End.mul_apply,hAw,hwAN]
    · rw [pow_one,hANAN,LinearMap.neg_apply,show N*A^2*N=N*(A^2*N) by noncomm_ring,Module.End.mul_apply,hwAN,map_zero,neg_zero]
    · rw [pow_one,hANAN2,LinearMap.zero_apply]
    · rw [pow_zero,mul_one,hAN2A,LinearMap.smul_apply,show N*A^2*N=N*(A^2*N) by noncomm_ring,Module.End.mul_apply,hwAN,map_zero,smul_zero]
    · rw [pow_one,hAN2AN,LinearMap.zero_apply]
    · rw [show A*N^2*A*N^2=(A*N^2*A*N)*N by noncomm_ring,hAN2AN,zero_mul,LinearMap.zero_apply]

#print axioms repeated_epsilon_gaps
end P10NativeGuardRepeatedEps
