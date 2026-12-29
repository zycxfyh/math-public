import P10LargeInterpolation
import P10NativeGuardGenericCoefficients
import P10NativeGuardPolyValues
import P10NativeGuardFormalValues
import P10NativeLocalAlgebra

/-! New characteristic-independent wrappers: use arbitrary five-point interpolation and exact prior algebraic proof declarations. Original accepted sources/objects remain unchanged. -/
noncomputable section
set_option maxHeartbeats 1500000

namespace P10NativeGuardGenericCoefficients
open P10NativeGuardCoefficients RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem source_coeffs_generic_five(T A:E)(ε p1 p0:K)(v w:W)
    (hA3:(A^3) w=0)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    let P0:=quad T p1 p0
    let C1:=T*A+A*T+p1 • A
    let Y0:=(2:K) • T v-v
    let Y1:=(2:K) • A v+T w+(ε-1) • w
    let Y2:=A w
    P0 Y0=0∧P0 Y1+C1 Y0=0∧P0 Y2+C1 Y1+(A^2) Y0=0∧
    C1 Y2+(A^2) Y1=0:=by
  dsimp
  let P0:=quad T p1 p0
  let C1:=T*A+A*T+p1 • A
  let Y0:=(2:K) • T v-v
  let Y1:=(2:K) • A v+T w+(ε-1) • w
  let Y2:=A w
  have he(u:K):sourceValue T A ε p1 p0 v w u=
    P0 Y0+u • (P0 Y1+C1 Y0)+u^2 • (P0 Y2+C1 Y1+(A^2) Y0)+u^3 • (C1 Y2+(A^2) Y1):=by
    have hz:A (A (A w))=0:=by simpa [pow_succ,Module.End.mul_apply] using hA3
    simp [sourceValue,quad,P0,C1,Y0,Y1,Y2,pow_two,pow_succ,
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hz] <;> module
  have hh:=cubic_coeffs_five (P0 Y0) _ _ _ hTwo hFive (fun u hu=>by rw [←he];exact h u hu)
  simpa [P0,C1,Y0,Y1,Y2] using hh
#print axioms source_coeffs_generic_five
end P10NativeGuardGenericCoefficients

namespace P10NativeGuardGenericCoefficients
open P10NativeGuardCoefficients RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem operator_coeffs_generic_five(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    let P0:=quad T p1 p0
    let C1:=T*A+A*T+p1 • A
    let J0:=(T-ε • 1)*((2:K) • T-1)
    let J1:=(2:K) • (T*A+A*T-A)
    let J2:=(2:K) • A^2
    P0*J0=0∧C1*J0+P0*J1=0∧
    A^2*J0+C1*J1+P0*J2=0∧A^2*J1+C1*J2=0∧A^2*J2=0:=by
  dsimp
  let P0:=quad T p1 p0
  let C1:=T*A+A*T+p1 • A
  let J0:=(T-ε • 1)*((2:K) • T-1)
  let J1:=(2:K) • (T*A+A*T-A)
  let J2:=(2:K) • A^2
  have he(u:K):opValue T A ε p1 p0 u=
      P0*J0+u • (C1*J0+P0*J1)+u^2 • (A^2*J0+C1*J1+P0*J2)+
      u^3 • (A^2*J1+C1*J2)+u^4 • (A^2*J2):=by
    apply LinearMap.ext
    intro x
    simp [opValue,quad,P0,C1,J0,J1,J2,pow_two,pow_succ,Module.End.mul_apply,
      Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module
  have hh:=quartic_coeffs_five (P0*J0) _ _ _ _ hTwo hFive (fun u=>by rw [←he];exact h u)
  simpa [P0,C1,J0,J1,J2] using hh
#print axioms operator_coeffs_generic_five
end P10NativeGuardGenericCoefficients

namespace P10NativeGuardPolyValues
open Polynomial P10NativeGuardCoefficients
open scoped Polynomial
variable {K R:Type*}[Field K][Ring R][Algebra K R]

theorem formal_zero_degree_four_five(p:R[X])(hd:p.natDegree≤4)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(h:∀u:K,atScalar u p=0):p=0:=by
  have hh:=quartic_coeffs_five (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)
    hTwo hFive (fun u=>by rw [←eval_degree_four p hd];exact h u)
  obtain ⟨h0,h1,h2,h3,h4⟩:=hh
  ext n
  by_cases hn:n≤4
  · obtain rfl|rfl|rfl|rfl|rfl : n=0∨n=1∨n=2∨n=3∨n=4:=by omega
    all_goals simp [h0,h1,h2,h3,h4]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<n),
      Polynomial.coeff_zero]
#print axioms formal_zero_degree_four_five
end P10NativeGuardPolyValues

namespace P10NativeGuardPolyValues
open Polynomial P10NativeGuardCoefficients
open scoped Polynomial
variable {K R:Type*}[Field K][Ring R][Algebra K R]

theorem formal_zero_degree_three_five(p:R[X])(hd:p.natDegree≤3)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(h:∀u:K,u≠0→atScalar u p=0):p=0:=by
  obtain ⟨h0,h1,h2,h3⟩:=cubic_coeffs_five (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3)
    hTwo hFive (fun u hu=>by rw [←eval_degree_three p hd];exact h u hu)
  ext n
  by_cases hn:n≤3
  · obtain rfl|rfl|rfl|rfl : n=0∨n=1∨n=2∨n=3:=by omega
    all_goals simp [h0,h1,h2,h3]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<n),
      Polynomial.coeff_zero]
#print axioms formal_zero_degree_three_five
end P10NativeGuardPolyValues

namespace P10NativeGuardFormalValues
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart P10NativeGuardPolyValues
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R]
  [AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
local notation "B"=>Module.End K (K×W)

theorem actual_formal_F1_five(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    qpoly (diagonal T) (diagonal A) p1 p0*
      opcol (diagonal T) (diagonal A) ε*C (diagonal (1:E))=0:=by
  have hdeg:(qpoly (diagonal T) (diagonal A) p1 p0*
      opcol (diagonal T) (diagonal A) ε*C (diagonal (1:E))).natDegree≤4:=by
    exact ndmul _ _ 4 0
      (ndmul _ _ 2 2 (qpoly_deg _ _ _ _) (opcol_deg _ _ _)) (by simp)
  apply formal_zero_degree_four_five _ hdeg hTwo hFive
  intro u;rw [corner_P_eval,h,diag_zero]
#print axioms actual_formal_F1_five
end P10NativeGuardFormalValues

namespace P10NativeGuardFormalValues
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart P10NativeGuardPolyValues
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R]
  [AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
local notation "B"=>Module.End K (K×W)

theorem actual_formal_F2_five(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hA3:(A^3) w=0)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    qpoly (diagonal T) (diagonal A) p1 p0*
      sourceInner (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε=0:=by
  let Q:=qpoly (diagonal T) (diagonal A) p1 p0
  let Y:=sourceInner (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε
  change Q*Y=0
  have hQ:Q.natDegree≤2:=qpoly_deg _ _ _ _
  have hY:Y.natDegree≤2:=sourceInner_deg _ _ _ _ _
  have hde:(Q*Y).natDegree≤4:=ndmul _ _ 2 2 hQ hY
  have h4:(Q*Y).coeff 4=0:=by
    change (Q*Y).coeff (2+2)=0
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hQ hY,qpoly_coeff2,sourceInner_coeff2]
    have he:(diagonal A)^2*(diagonal A*column (K:=K) w)=column (K:=K) ((A^3) w):=by
      rw [pow_two,mul_assoc,diagonal_column,diagonal_column,diagonal_column]
      congr 1 <;> simp [pow_succ,Module.End.mul_apply]
    rw [he,hA3,col_zero]
  apply formal_zero_degree_three_five _ (degree_drop4 _ hde h4) hTwo hFive
  intro u hu
  dsimp [Q,Y]
  rw [source_eval,h _ hu,col_zero]
#print axioms actual_formal_F2_five
end P10NativeGuardFormalValues

namespace P10NativeGuardFormalValues
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart P10NativeGuardPolyValues
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R]
  [AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
local notation "B"=>Module.End K (K×W)

theorem actual_formal_seedV_five(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hA3:(A^3) w=0)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    qpoly (diagonal T) (diagonal A) p1 p0*
      defcol (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε=0:=by
  rw [defcol_source,←mul_assoc,actual_formal_F2_five _ _ _ _ _ _ _ hTwo hFive hA3 h,zero_mul]
#print axioms actual_formal_seedV_five
end P10NativeGuardFormalValues

namespace RankFiveQ1IdempotentSourceQuartic
open Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem constant_source_five(T A:E)(ε p1 p0:K)(v w:W)
    (h3:A (A (A w))=0)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    quad T p1 p0 ((2:K) • T v-v)=0:=by
  let P0:=quad T p1 p0
  let C1:=T*A+A*T+p1 • A
  let F0:W:=(2:K) • T v-v
  let F1:W:=(2:K) • A v+T w+(ε-1) • w
  let F2:W:=A w
  have hExpand(u:K):sourceValue T A ε p1 p0 v w u=
      P0 F0+u • (P0 F1+C1 F0)+u^2 • (P0 F2+C1 F1+(A^2) F0)+
      u^3 • (C1 F2+(A^2) F1):=by
    simp [sourceValue,quad,P0,C1,F0,F1,F2,pow_two,pow_succ,
      Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,h3]
      <;> module
  exact (P10NativeGuardCoefficients.cubic_coeffs_five (P0 F0)
    (P0 F1+C1 F0) (P0 F2+C1 F1+(A^2) F0) (C1 F2+(A^2) F1)
    hTwo hFive (fun u hu=>by rw [←hExpand];exact h u hu)).1
#print axioms constant_source_five
end RankFiveQ1IdempotentSourceQuartic

namespace RankFiveQ1IdempotentResonance
open RankFiveQ1IdempotentSourceQuartic
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem first_coefficient_five(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    (T*A+A*T+p1 • A)*((T-ε • 1)*((2:K) • T-1))+
      quad T p1 p0*((2:K) • (T*A+A*T-A))=0:=by
  let P0:=quad T p1 p0
  let C1:=T*A+A*T+p1 • A
  let J0:=(T-ε • 1)*((2:K) • T-1)
  let J1:=(2:K) • (T*A+A*T-A)
  let J2:=(2:K) • A^2
  have hExpand(u:K):opValue T A ε p1 p0 u=
      P0*J0+u • (C1*J0+P0*J1)+u^2 • (A^2*J0+C1*J1+P0*J2)+
      u^3 • (A^2*J1+C1*J2)+u^4 • (A^2*J2):=by
    apply LinearMap.ext
    intro x
    simp [opValue,quad,P0,C1,J0,J1,J2,pow_two,pow_succ,Module.End.mul_apply,
      Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module
  exact (P10NativeGuardCoefficients.quartic_coeffs_five (P0*J0)
    (C1*J0+P0*J1) (A^2*J0+C1*J1+P0*J2) (A^2*J1+C1*J2) (A^2*J2)
    hTwo hFive (fun u=>by rw [←hExpand];exact h u)).2.1
#print axioms first_coefficient_five
end RankFiveQ1IdempotentResonance

namespace RankFiveQ1IdempotentResonance
open RankFiveQ1IdempotentSourceQuartic
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem resonant_A_five(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,opValue T A ε p1 p0 u=0)
    (y:W)(hy:T y=(1/2:K) • y):
    quad T p1 p0 ((2:K) • T (A y)-A y)=0:=by
  have hhalf:(2:K)*(1/2)=1:=by field_simp [hTwo]
  have h0:((T-ε • 1)*((2:K) • T-1)) y=0:=by
    rw [Module.End.mul_apply]
    have hz : ((2:K) • T-1) y=0 := by
      rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hy,smul_smul,hhalf,one_smul,sub_self]
    rw [hz,map_zero]
  have h1:((2:K) • (T*A+A*T-A)) y=(2:K) • T (A y)-A y:=by
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,hy,map_smul,smul_add,smul_sub,smul_smul,hhalf,one_smul]
    module
  have hh:=congrArg (fun f:E=>f y) (first_coefficient_five T A ε p1 p0 hTwo hFive h)
  change ((T*A+A*T+p1 • A)*((T-ε • 1)*((2:K) • T-1))+quad T p1 p0*((2:K) • (T*A+A*T-A))) y = (0:E) y at hh
  rw [LinearMap.add_apply,Module.End.mul_apply,h0,map_zero,zero_add,Module.End.mul_apply,h1,LinearMap.zero_apply] at hh
  exact hh
#print axioms resonant_A_five
end RankFiveQ1IdempotentResonance
