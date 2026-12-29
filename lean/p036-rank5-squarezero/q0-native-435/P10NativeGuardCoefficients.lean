import P10NativeTrainBridge
import P10NativeGuardRepeatedEps
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! UNCOMPILED. All source/operator coefficients, extracted from actual
p-chart values on exactly the allowed finite fields; it adds no new
principal assumptions. A³ w=0 follows from original rank at weight0. -/
noncomputable section
namespace P10NativeGuardCoefficients
open Q0Native P10NativeChart P10NativeTrainBridge
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P10NativeGuardRepeatedEps
variable {K V X:Type*}[Field K][AddCommGroup V][Module K V]
  [AddCommGroup X][Module K X]

theorem cubic_coeffs(a b c d:X)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (h:∀u:K,u≠0→a+u • b+u^2 • c+u^3 • d=0):
    a=0∧b=0∧c=0∧d=0:=by
  have h1:=h 1 one_ne_zero
  have hn1:=h (-1) (neg_ne_zero.mpr one_ne_zero)
  have h2:=h 2 hTwo
  have hn2:=h (-2) (neg_ne_zero.mpr hTwo)
  have h6:(6:K)≠0:=by rw [show (6:K)=2*3 by norm_num];exact mul_ne_zero hTwo hThree
  have h12:(12:K)≠0:=by rw [show (12:K)=2*6 by norm_num];exact mul_ne_zero hTwo h6
  have ha:(6:K) • a=0:=by
    linear_combination (norm:=module) (4:K) • h1+(4:K) • hn1-h2-hn2
  have hb:(12:K) • b=0:=by
    linear_combination (norm:=module) (8:K) • h1-(8:K) • hn1-h2+hn2
  have hd:(12:K) • d=0:=by
    linear_combination (norm:=module) h2-hn2-(2:K) • h1+(2:K) • hn1
  have ha0:=cancel_scalar 6 h6 _ ha
  have hb0:=cancel_scalar 12 h12 _ hb
  have hd0:=cancel_scalar 12 h12 _ hd
  have hc:c=0:=by simpa [ha0,hb0,hd0] using h1
  exact ⟨ha0,hb0,hc,hd0⟩

theorem quartic_coeffs(a b c d e:X)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (h:∀u:K,a+u • b+u^2 • c+u^3 • d+u^4 • e=0):
    a=0∧b=0∧c=0∧d=0∧e=0:=by
  have ha:a=0:=by simpa using h 0
  have h1:=h 1;have hn1:=h (-1);have h2:=h 2;have hn2:=h (-2)
  have h6:(6:K)≠0:=by rw [show (6:K)=2*3 by norm_num];exact mul_ne_zero hTwo hThree
  have h12:(12:K)≠0:=by rw [show (12:K)=2*6 by norm_num];exact mul_ne_zero hTwo h6
  have h24:(24:K)≠0:=by rw [show (24:K)=2*12 by norm_num];exact mul_ne_zero hTwo h12
  have he:(24:K) • e=0:=by
    linear_combination (norm:=module) h2+hn2-(4:K) • h1-(4:K) • hn1+(6:K) • ha
  have he0:=cancel_scalar 24 h24 _ he
  have h' : ∀u:K,u≠0→a+u • b+u^2 • c+u^3 • d=0:=by
    intro u hu;simpa [he0] using h u
  obtain ⟨_,hb,hc,hd⟩:=cubic_coeffs a b c d hTwo hThree h'
  exact ⟨ha,hb,hc,hd,he0⟩

variable {m:Mul K V}{N p:V}{S:Submodule K V}
local notation "E"=>Module.End K S

/-- The padded literal weight-zero principal train equation is precisely
A³w=0 for this actual chart. No new nilpotency hypothesis. -/
theorem actual_A3_w(ω:V→ₗ[K]K)(G:V)(h:Conditions m ω G N S)(c:Chart m N p S):
    (c.A^3) c.w=0:=by
  obtain ⟨co,hco⟩:=rank_pad m ω h.rank
  have hpp:pp m N 4=0:=by
    have hh:=hco N
    have hz:∀i:Nat,i<4→(co i*(ω N)^(4-i)) • pp m N i=0:=by
      intro i hi
      have hn:4-i≠0:=by omega
      simp [h.split.weightN,zero_pow hn]
    rw [Finset.sum_eq_zero (fun i hi=>hz i (Finset.mem_range.mp hi)),add_zero] at hh
    exact hh
  apply Subtype.ext
  have he:((c.A^3) c.w).1=pp m N 4:=by
    simp [pp,pow_succ,Module.End.mul_apply,Module.End.one_apply,c.actionA,c.nn]
  rw [he,hpp];rfl

/-- Actual source coefficients of degrees zero through three. -/
theorem source_coeffs(T A:E)(ε p1 p0:K)(v w:S)
    (hA3:(A^3) w=0)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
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
  have hh:=cubic_coeffs (P0 Y0) _ _ _ hTwo hThree (fun u hu=>by rw [←he];exact h u hu)
  simpa [P0,C1,Y0,Y1,Y2] using hh

theorem operator_coeffs(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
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
  have hh:=quartic_coeffs (P0*J0) _ _ _ _ hTwo hThree (fun u=>by rw [←he];exact h u)
  simpa [P0,C1,J0,J1,J2] using hh

#print axioms cubic_coeffs
#print axioms quartic_coeffs
#print axioms actual_A3_w
#print axioms source_coeffs
#print axioms operator_coeffs
end P10NativeGuardCoefficients
