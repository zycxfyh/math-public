import P10NativeGuardFormalChart
import P10NativeGuardCoefficients
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! UNCOMPILED finite-value-to-formal-polynomial bridge. Native
Polynomial over an arbitrary noncommutative K-algebra, with a
central evaluation point. No general finite-field function extensionality. -/
noncomputable section
namespace P10NativeGuardPolyValues
open Polynomial P10NativeGuardCoefficients
open scoped Polynomial
variable {K R:Type*}[Field K][Ring R][Algebra K R]

def atScalar(u:K):R[X]→+*R:=
  Polynomial.eval₂RingHom' (RingHom.id R) (algebraMap K R u)
    (fun a=>(Algebra.commutes u a).symm)

@[simp] theorem atScalar_C(u:K)(a:R):atScalar u (C a)=a:=by
  change Polynomial.eval₂ (RingHom.id R) (algebraMap K R u) (C a)=a
  simp
@[simp] theorem atScalar_X(u:K):atScalar u (X:R[X])=algebraMap K R u:=by
  change Polynomial.eval₂ (RingHom.id R) (algebraMap K R u) X=algebraMap K R u
  simp

/-- Central K-scalar multiplication commutes with evaluating a formal
polynomial with arbitrary (possibly noncommuting) coefficients. -/
theorem smul_polynomial_C(c:K)(p:R[X]):
    c • p=C (algebraMap K R c)*p:=by
  ext n
  simp [Polynomial.coeff_smul,Polynomial.coeff_C_mul,Algebra.smul_def]

@[simp] theorem atScalar_smul(u c:K)(p:R[X]):
    atScalar u (c • p)=c • atScalar u p:=by
  rw [smul_polynomial_C,map_mul,atScalar_C,Algebra.smul_def]

theorem atScalar_term(u:K)(a:R)(i:Nat):
    atScalar u (C a*X^i)=u^i • a:=by
  rw [map_mul,map_pow,atScalar_C,atScalar_X,←map_pow,Algebra.smul_def]
  exact (Algebra.commutes (u^i) a).symm

theorem eval_degree_four(p:R[X])(hd:p.natDegree≤4)(u:K):
    atScalar u p=p.coeff 0+u • p.coeff 1+u^2 • p.coeff 2+
      u^3 • p.coeff 3+u^4 • p.coeff 4:=by
  have he:=p.as_sum_range_C_mul_X_pow' (n:=5) (by omega)
  have hh:=congrArg (atScalar u) he
  simp only [map_sum,atScalar_term] at hh
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,
    pow_zero,one_smul,pow_one,zero_add] using hh

theorem eval_degree_three(p:R[X])(hd:p.natDegree≤3)(u:K):
    atScalar u p=p.coeff 0+u • p.coeff 1+u^2 • p.coeff 2+u^3 • p.coeff 3:=by
  have he:=p.as_sum_range_C_mul_X_pow' (n:=4) (by omega)
  have hh:=congrArg (atScalar u) he
  simp only [map_sum,atScalar_term] at hh
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,
    pow_zero,one_smul,pow_one,zero_add] using hh

/-- All five points used in F1 are distinct precisely in the original
characteristic not 2 or 3. -/
theorem formal_zero_degree_four(p:R[X])(hd:p.natDegree≤4)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(h:∀u:K,atScalar u p=0):p=0:=by
  have hh:=quartic_coeffs (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)
    hTwo hThree (fun u=>by rw [←eval_degree_four p hd];exact h u)
  obtain ⟨h0,h1,h2,h3,h4⟩:=hh
  ext n
  by_cases hn:n≤4
  · obtain rfl|rfl|rfl|rfl|rfl : n=0∨n=1∨n=2∨n=3∨n=4:=by omega
    all_goals simp [h0,h1,h2,h3,h4]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<n),
      Polynomial.coeff_zero]

/-- F2 uses only the four nonzero points, after its degree-four
coefficient has been proven zero by the actual weight-zero train. -/
theorem formal_zero_degree_three(p:R[X])(hd:p.natDegree≤3)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(h:∀u:K,u≠0→atScalar u p=0):p=0:=by
  obtain ⟨h0,h1,h2,h3⟩:=cubic_coeffs (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3)
    hTwo hThree (fun u hu=>by rw [←eval_degree_three p hd];exact h u hu)
  ext n
  by_cases hn:n≤3
  · obtain rfl|rfl|rfl|rfl : n=0∨n=1∨n=2∨n=3:=by omega
    all_goals simp [h0,h1,h2,h3]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<n),
      Polynomial.coeff_zero]

/-- A degree bound plus leading known zero is enough without assuming
the degree is attained. -/
theorem degree_drop4(p:R[X])(hd:p.natDegree≤4)(h4:p.coeff 4=0):p.natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases h:n=4
  · simpa [h] using h4
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

#print axioms formal_zero_degree_four
#print axioms formal_zero_degree_three
end P10NativeGuardPolyValues
