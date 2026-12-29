import P10NativeGuardWordFinish
import P10NativeGuardRepeatedIntegration

/-! UNCOMPILED complete repeated-root consumer: all coefficients are
derived from F1/F2/F3 and actual monogenicity, then the two ring cores
are called. No old 293-module theorem is an assumed premise. -/
noncomputable section
namespace P10NativeGuardRepeatedResult
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardScalarPolys P10NativeGuardRepeatedIntegration
open P10NativeGuardRepeatedEps P10NativeGuardRepeatedHalf P10NativeGuardCornerPencil
open P10NativeGuardWordFinish P10NativeGuardFormalValues
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem epsilon_coefficients(N A:E)(hTwo:(2:K)≠0)
    (h4:(pencil N A)^4=0)
    (hF:(pencil N A)^2*(C N+(2:K) • (C A*X))=0):
    N^3=0∧A^3=0∧
    N*A*N+A*N^2+(2:K) • (N^2*A)=0∧
    A^2*N+(2:K) • (N*A^2)+(2:K) • (A*N*A)=0∧
    A^2*N^2=0∧A^2*N*A=0∧N^2*A^2=0∧N^2*A*N=0∧
    N^2*A+N*A*N+A*N^2=-(N^2*A)∧
    (2:K) • (N*A^2+A*N*A+A^2*N)=A^2*N:=by
  let H:=pencil N A
  obtain ⟨h20,h21,h22⟩:=H2_coeffs N A
  obtain ⟨h30,h31,h32,h33⟩:=H3_coeffs N A
  obtain ⟨hN,hA⟩:=epsilon_formal N A h4 hF
  have hF':H^2*C N+(2:K) • ((H^2*C A)*X)=0:=by
    simpa [H,mul_add,mul_smul_comm,←mul_assoc] using hF
  have h0:=congrArg (fun p:E[X]=>p.coeff 0) hF'
  have h1:=congrArg (fun p:E[X]=>p.coeff 1) hF'
  have h2:=congrArg (fun p:E[X]=>p.coeff 2) hF'
  have h3:=congrArg (fun p:E[X]=>p.coeff 3) hF'
  have hdH:(H^2).natDegree≤2:=by rw [pow_two];exact ndmul _ _ 1 1 (pencil_deg N A) (pencil_deg N A)
  have h23:(H^2).coeff 3=0:=coeff_eq_zero_of_natDegree_lt (by omega)
  have h20':(H^2).coeff 0=N^2:=h20
  have h21H:(H^2).coeff 1=N*A+A*N:=h21
  have h22H:(H^2).coeff 2=A^2:=h22
  simp only [Polynomial.coeff_add,Polynomial.coeff_mul_C,Polynomial.coeff_mul_X_zero,
    Polynomial.coeff_mul_X,Polynomial.coeff_smul,Polynomial.coeff_zero,h20',h21H,h22H,h23,
    zero_mul,smul_zero,add_zero,zero_add] at h0 h1 h2 h3
  have hN3:N^3=0:=by simpa only [←pow_succ] using h0
  have hR1:N*A*N+A*N^2+(2:K) • (N^2*A)=0:=by
    simpa only [add_mul,pow_two,mul_assoc,add_assoc] using h1
  have hR2:A^2*N+(2:K) • (N*A^2)+(2:K) • (A*N*A)=0:=by
    simpa only [add_mul,pow_two,mul_assoc,smul_add,add_assoc] using h2
  have hA3:A^3=0:=by
    apply cancel_scalar 2 hTwo
    simpa only [←pow_succ] using h3
  have hk1:N^2*A+N*A*N+A*N^2=-(N^2*A):=by linear_combination (norm:=module) hR1
  have hk2:(2:K) • (N*A^2+A*N*A+A^2*N)=A^2*N:=by
    linear_combination (norm:=module) hR2
  have h11:=congrArg (fun p:E[X]=>p.coeff 1) hN
  have h12:=congrArg (fun p:E[X]=>p.coeff 2) hN
  have h21':=congrArg (fun p:E[X]=>p.coeff 1) hA
  have h22':=congrArg (fun p:E[X]=>p.coeff 2) hA
  have hN2AN:N^2*A*N=0:=by
    have hh:-(N^2*A*N)=0:=by simpa only [Polynomial.coeff_mul_C,h31,hk1,neg_mul,Polynomial.coeff_zero] using h11
    exact neg_eq_zero.mp hh
  have hN2A2:N^2*A^2=0:=by
    change ((pencil N A)^3*C A).coeff 1=(0:E[X]).coeff 1 at h21'
    rw [Polynomial.coeff_mul_C,h31,hk1,Polynomial.coeff_zero,neg_mul, mul_assoc,←pow_two] at h21'
    exact neg_eq_zero.mp h21' 
  have hA2N2:A^2*N^2=0:=by
    have hh:(N*A^2+A*N*A+A^2*N)*N=0:=by simpa only [Polynomial.coeff_mul_C,h32,Polynomial.coeff_zero] using h12
    have he:=congrArg (fun x:E=>x*N) hk2
    rw [smul_mul_assoc,hh,smul_zero,mul_assoc,←pow_two] at he
    exact he.symm
  have hA2NA:A^2*N*A=0:=by
    have hh:(N*A^2+A*N*A+A^2*N)*A=0:=by simpa only [Polynomial.coeff_mul_C,h32,Polynomial.coeff_zero] using h22'
    have he:=congrArg (fun x:E=>x*A) hk2
    rw [smul_mul_assoc,hh,smul_zero] at he
    exact he.symm
  exact ⟨hN3,hA3,hR1,hR2,hA2N2,hA2NA,hN2A2,hN2AN,hk1,hk2⟩

theorem half_coefficients(N A:E)(h4:(pencil N A)^4=0)
    (hF:(pencil N A)^2*C N=0):
    HalfRing A N∧
      N^2*A+N*A*N+A*N^2=N^2*A∧
      N*A^2+A*N*A+A^2*N=N*A^2+A*N*A:=by
  obtain ⟨h20,h21,h22⟩:=H2_coeffs N A
  obtain ⟨h30,h31,h32,h33⟩:=H3_coeffs N A
  have hA:=half_formal N A h4 hF
  have h0:=congrArg (fun p:E[X]=>p.coeff 0) hF
  have h1:=congrArg (fun p:E[X]=>p.coeff 1) hF
  have h2:=congrArg (fun p:E[X]=>p.coeff 2) hF
  have hn3:N^3=0:=by
    rw [Polynomial.coeff_mul_C,h20,Polynomial.coeff_zero,←pow_succ] at h0
    exact h0
  have hnan:N*A*N=-(A*N^2):=by
    have hh:N*A*N+A*N^2=0:=by
      rw [Polynomial.coeff_mul_C,h21,Polynomial.coeff_zero,add_mul] at h1
      simpa only [pow_two,mul_assoc] using h1
    linear_combination (norm:=module) hh
  have ha2n:A^2*N=0:=by simpa only [Polynomial.coeff_mul_C,h22,Polynomial.coeff_zero] using h2
  have hk1:N^2*A+N*A*N+A*N^2=N^2*A:=by rw [hnan];abel
  have hk2:N*A^2+A*N*A+A^2*N=N*A^2+A*N*A:=by rw [ha2n,add_zero]
  have hA1:=congrArg (fun p:E[X]=>p.coeff 1) hA
  have hA2:=congrArg (fun p:E[X]=>p.coeff 2) hA
  have hA3:=congrArg (fun p:E[X]=>p.coeff 3) hA
  have hn2a2:N^2*A^2=0:=by
    rw [Polynomial.coeff_mul_C,h31,hk1,Polynomial.coeff_zero,mul_assoc,←pow_two] at hA1
    exact hA1
  have hna3:N*A^3=-(A*N*A^2):=by
    have hh:N*A^3+A*N*A^2=0:=by
      rw [Polynomial.coeff_mul_C,h32,hk2,Polynomial.coeff_zero,add_mul] at hA2
      simpa only [pow_succ,pow_two,pow_zero,one_mul,mul_assoc] using hA2
    linear_combination (norm:=module) hh
  have ha4:A^4=0:=by
    rw [Polynomial.coeff_mul_C,h33,Polynomial.coeff_zero,←pow_succ] at hA3
    exact hA3
  exact ⟨⟨hn3,hnan,ha2n,hn2a2,hna3,ha4⟩,hk1,hk2⟩

theorem shift_generation(A T:E)(b:K)(v w:W)(h:Generated A T v w):
    Generated A (T-b • 1) v w:=by
  intro L hv hw hA hN
  apply h L hv hw hA
  intro x hx
  have he:T x=(T-b • 1) x+b • x:=by
    simp [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
  rw [he]
  exact L.add_mem (hN x hx) (L.smul_mem _ hx)

#print axioms epsilon_coefficients
#print axioms half_coefficients
#print axioms shift_generation
end P10NativeGuardRepeatedResult
