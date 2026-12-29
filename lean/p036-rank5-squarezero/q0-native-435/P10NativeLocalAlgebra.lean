import P10NativeTriangular
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-! Standalone Lean 4.35 candidate, adapted only from the existing uncompiled generic P10 proof. No prior RankFive objects, all dependencies explicit. Independent mathematical layer only; actual original word guards are not proven here. -/
noncomputable section
namespace RankFiveQ1IdempotentSpectrumTail
open Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Monic explicit homogeneous scaling of the original quartic annihilator.
The expression makes sense at a=0; no inverse or skipped zero resonance. -/
def quartic(a q2 q1 q0:K):K[X]:=
  (X^3+C (a*q2)*X^2+C (a^2*q1)*X+C (a^3*q0))*(X-C (a/2))

theorem quartic_ann(T:E)(a q2 q1 q0:K)
    (h:(T^3+q2 • T^2+q1 • T+q0 • (1:E))*(T-(1/2:K) • 1)=0):
    aeval (a • T) (quartic a q2 q1 q0)=0:=by
  have hC:aeval (a • T) (X^3+C (a*q2)*X^2+C (a^2*q1)*X+C (a^3*q0))=
      a^3 • (T^3+q2 • T^2+q1 • T+q0 • (1:E)):=by
    apply LinearMap.ext
    intro x
    simp [Polynomial.aeval_C,Polynomial.aeval_X,pow_succ,Module.End.mul_apply,
      LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
      Algebra.algebraMap_eq_smul_one,map_smul,map_add,smul_add,smul_smul] <;> module
  have hL:aeval (a • T) (X-C (a/2))=a • (T-(1/2:K) • 1):=by
    apply LinearMap.ext
    intro x
    simp [Polynomial.aeval_C,Polynomial.aeval_X,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,Algebra.algebraMap_eq_smul_one,
      smul_smul,smul_sub,div_eq_mul_inv] <;> module
  rw [quartic,map_mul,hC,hL,smul_mul_assoc,mul_smul_comm,h,smul_zero,smul_zero]

/-- Degree bookkeeping for the explicit polynomial; scalars may vanish. -/
theorem scaled_cubic_monic_degree(a b c:K):
    let p:K[X]:=X^3+C a*X^2+C b*X+C c
    p.Monic ∧ p.natDegree=3:=by
  let p:K[X]:=X^3+C a*X^2+C b*X+C c
  change p.Monic ∧ p.natDegree=3
  have h3:p.coeff 3=1:=by simp [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]
  have hle:p.natDegree≤3:=by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h1:n≠1:=by omega
    have h2:n≠2:=by omega
    have h3:n≠3:=by omega
    have h0:n≠0:=by omega
    simp [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,h1,h2,h3,h0,
      Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h0]
  have hnd:p.natDegree=3:=natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h3];exact one_ne_zero)
  exact ⟨by rw [Monic,leadingCoeff,hnd,h3],hnd⟩

theorem quartic_monic_degree(a q2 q1 q0:K):
    (quartic a q2 q1 q0).Monic ∧
    (quartic a q2 q1 q0).natDegree=4:=by
  obtain ⟨hm,hd⟩:=scaled_cubic_monic_degree (a*q2) (a^2*q1) (a^3*q0)
  have hl: (X-C (a/2)).Monic := monic_X_sub_C _
  refine ⟨hm.mul hl,?_⟩
  rw [quartic,hm.natDegree_mul hl,hd,natDegree_X_sub_C]

#print axioms quartic_ann
#print axioms quartic_monic_degree
end RankFiveQ1IdempotentSpectrumTail

namespace RankFiveQ1IdempotentSourceQuartic
open Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

def quad(T:E)(p1 p0:K):E:=T^2+p1 • T+p0 • 1
def sourceValue(T A:E)(ε p1 p0:K)(v w:W)(u:K):W:=
  quad (T+u • A) p1 p0
    ((2:K) • (T+u • A) v-v+u • ((T+u • A) w+(ε-1) • w))

/-- Four evaluations suffice in characteristic five too: the leading
quartic coefficient is the already vanishing A³ w. -/
theorem constant_source(T A:E)(ε p1 p0:K)(v w:W)
    (h3:A (A (A w))=0)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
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
  have h1:=h 1 one_ne_zero
  have hn1:=h (-1) (neg_ne_zero.mpr one_ne_zero)
  have h2:=h 2 hTwo
  have hn2:=h (-2) (neg_ne_zero.mpr hTwo)
  rw [hExpand] at h1 hn1 h2 hn2
  have hz:(6:K) • P0 F0=0:=by
    linear_combination (norm:=module) (4:K) • h1+(4:K) • hn1-h2-hn2
  have hs:(6:K)≠0:=by
    rw [show (6:K)=2*3 by norm_num]
    exact mul_ne_zero hTwo hThree
  exact (smul_eq_zero.mp hz).resolve_left hs

def scaledThree(a p1 p0:K):K[X]:=(X-C (a/2))*(X^2+C (a*p1)*X+C (a^2*p0))

/-- Homogeneous scaling: no division by a, including zero. -/
theorem scaled_source(T:E)(v:W)(a p1 p0:K)(hTwo:(2:K)≠0)
    (h:quad T p1 p0 ((2:K) • T v-v)=0):
    aeval (a • T) (scaledThree a p1 p0) v=0:=by
  let P0:=quad T p1 p0
  have hhalf:(2:K)*(1/2)=1:=by field_simp [hTwo]
  have hv:P0 (T v-(1/2:K) • v)=0:=by
    have hh:(2:K) • P0 (T v-(1/2:K) • v)=0:=by
      simp only [map_sub,map_smul,smul_sub,smul_smul,hhalf,one_smul]
      exact (show P0 ((2:K) • T v-v)=0 from h) |> fun hh => by simpa only [map_sub,map_smul] using hh
    exact (smul_eq_zero.mp hh).resolve_left hTwo
  have hp:aeval (a • T) (X^2+C (a*p1)*X+C (a^2*p0))=a^2 • P0:=by
    apply LinearMap.ext
    intro x
    simp [P0,quad,pow_two,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.add_apply,LinearMap.smul_apply,Algebra.algebraMap_eq_smul_one,
      map_add,map_smul,smul_add,smul_smul] <;> module
  have hl:aeval (a • T) (X-C (a/2))=a • (T-(1/2:K) • 1):=by
    apply LinearMap.ext
    intro x
    simp [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      Algebra.algebraMap_eq_smul_one,div_eq_mul_inv,smul_sub,smul_smul] <;> module
  have hcomm:(X-C (a/2))*(X^2+C (a*p1)*X+C (a^2*p0))=
      (X^2+C (a*p1)*X+C (a^2*p0))*(X-C (a/2)):=mul_comm _ _
  rw [scaledThree,hcomm,map_mul,hp,hl,Module.End.mul_apply]
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,Module.End.one_apply,hv,smul_zero,smul_zero]

#print axioms constant_source
#print axioms scaled_source
end RankFiveQ1IdempotentSourceQuartic

namespace RankFiveQ1IdempotentResonance
open RankFiveQ1IdempotentSourceQuartic
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

def opValue(T A:E)(ε p1 p0 u:K):E:=
  let U:=T+u • A
  quad U p1 p0 * (((2*ε-1)*u) • A+(U-ε • 1)*((2:K) • U-1))

/-- Exact coefficient of u, isolated from a degree≤4 End-valued polynomial
by four evaluations; all even terms and the cubic odd term cancel. -/
theorem first_coefficient(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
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
  have hp:=h 1
  have hn:=h (-1)
  have hp2:=h 2
  have hn2:=h (-2)
  rw [hExpand] at hp hn hp2 hn2
  have he:(12:K) • (C1*J0+P0*J1)=0:=by
    linear_combination (norm:=module) (8:K) • hp-(8:K) • hn-hp2+hn2
  have h12:(12:K)≠0:=by
    rw [show (12:K)=2*2*3 by norm_num]
    exact mul_ne_zero (mul_ne_zero hTwo hTwo) hThree
  exact (smul_eq_zero.mp he).resolve_left h12

/-- The actual resonance cancellation needed by the paired feature
operator; no diagonalizability or distinct-root hypothesis. -/
theorem resonant_A(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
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
  have hh:=congrArg (fun f:E=>f y) (first_coefficient T A ε p1 p0 hTwo hThree h)
  change ((T*A+A*T+p1 • A)*((T-ε • 1)*((2:K) • T-1))+quad T p1 p0*((2:K) • (T*A+A*T-A))) y = (0:E) y at hh
  rw [LinearMap.add_apply,Module.End.mul_apply,h0,map_zero,zero_add,Module.End.mul_apply,h1,LinearMap.zero_apply] at hh
  exact hh

#print axioms first_coefficient
#print axioms resonant_A
end RankFiveQ1IdempotentResonance
