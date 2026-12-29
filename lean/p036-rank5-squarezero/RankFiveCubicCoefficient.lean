import RankFiveBaseChangeCore
import Mathlib.Tactic.Module

namespace RankFiveCubicCoefficient
open RankFiveBaseChangeCore
variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

def Q (T : R) (q2 q1 q0 : K) := T*T*T+q2 • (T*T)+q1 • T+q0 • 1
def p0 (B:R) (q2 q1 q0:K) := Q B q2 q1 q0
def p1 (B X:R) (q2 q1:K) :=
  B*B*X+B*X*B+X*B*B+q2 • (B*X+X*B)+q1 • X
def p2 (B X:R) (q2:K) := B*X*X+X*B*X+X*X*B+q2 • (X*X)

theorem cubic_expand (B X:R) (q2 q1 q0 t:K) (hX:X*X*X=0) :
    Q (B+t • X) q2 q1 q0 =
      p0 B q2 q1 q0+t • p1 B X q2 q1+t^2 • p2 B X q2 := by
  simp only [Q,p0,p1,p2,add_mul,mul_add,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,smul_add,smul_smul,hX,smul_zero,add_zero]
  module

def expr (B X C₀ C₁ C₂ Z₀ Z₁ Z₂ : R) (q2 q1 q0 t:K) : R :=
  let T:=B+t • X
  let Y₀:=C₀+t • Z₀
  let Y₁:=C₁+t • Z₁
  let Y₂:=C₂+t • Z₂
  Q T q2 q1 q0*((2:K) • T-1)+T*T*Y₀+T*Y₁+Y₂+
    q2 • (T*Y₀+Y₁)+q1 • Y₀

def s0 (B:R) := B*B
def s1 (B X:R) := B*X+X*B
def s2 (X:R) := X*X
def r0 (B:R) := (2:K) • B-1
def r1 (X:R) := (2:K) • X

def coeffs (B X C₀ C₁ C₂ Z₀ Z₁ Z₂:R) (q2 q1 q0:K) : Coeffs R :=
  ⟨p0 B q2 q1 q0*r0 (K:=K) B+s0 B*C₀+B*C₁+C₂+
      q2 • (B*C₀+C₁)+q1 • C₀,
    p0 B q2 q1 q0*r1 (K:=K) X+p1 B X q2 q1*r0 (K:=K) B+
      s0 B*Z₀+s1 B X*C₀+B*Z₁+X*C₁+Z₂+
      q2 • (B*Z₀+X*C₀+Z₁)+q1 • Z₀,
    p1 B X q2 q1*r1 (K:=K) X+p2 B X q2*r0 (K:=K) B+
      s1 B X*Z₀+s2 X*C₀+X*Z₁+q2 • (X*Z₀),
    p2 B X q2*r1 (K:=K) X+s2 X*Z₀,
    0⟩

theorem expression_expand (B X C₀ C₁ C₂ Z₀ Z₁ Z₂:R) (q2 q1 q0 t:K)
    (hX:X*X*X=0) :
    expr B X C₀ C₁ C₂ Z₀ Z₁ Z₂ q2 q1 q0 t =
      evalC (coeffs B X C₀ C₁ C₂ Z₀ Z₁ Z₂ q2 q1 q0) t := by
  dsimp only [expr]
  rw [cubic_expand B X q2 q1 q0 t hX]
  simp only [coeffs,evalC,s0,s1,s2,r0,r1,sub_eq_add_neg,add_mul,mul_add,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_smul,smul_zero]
  module

/-- No interpolation black box: actual finite extraction over fields of
characteristic different from two and three. The monic cubic train
coefficient is exactly the Suttles obstruction after X^3=0. -/
theorem obstruction_zero (B X C₀ C₁ C₂ Z Z₁ Z₂:R) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) (hX:X*X*X=0)
    (h:∀t:K,expr B X C₀ C₁ C₂ ((2:K) • Z-X) Z₁ Z₂ q2 q1 q0 t=0) :
    X*X*B*X+X*B*X*X+X*X*Z=0 := by
  have hc : coeffs B X C₀ C₁ C₂ ((2:K) • Z-X) Z₁ Z₂ q2 q1 q0=zeroC := by
    apply zero_coeffs _ hTwo hThree
    intro t
    rw [←expression_expand B X C₀ C₁ C₂ ((2:K) • Z-X) Z₁ Z₂ q2 q1 q0 t hX,h]
  have h3:=congrArg Coeffs.c3 hc
  have hh : (2:K) • (X*X*B*X+X*B*X*X+X*X*Z)=0 := by
    calc
      _ = (coeffs B X C₀ C₁ C₂ ((2:K) • Z-X) Z₁ Z₂ q2 q1 q0).c3 := by
        simp only [coeffs,p2,r1,s2,sub_eq_add_neg,add_mul,mul_add, mul_neg,
          Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_smul,
          ←mul_assoc,hX,mul_zero,smul_zero,add_zero,neg_zero]
        -- B*(X*X*X) and the mixed term need the same associations.
        rw [show B*X*X*X=B*(X*X*X) by simp [mul_assoc],hX,mul_zero]
        module
      _=0 := h3
  exact (smul_eq_zero.mp hh).resolve_left hTwo

#print axioms cubic_expand
#print axioms expression_expand
#print axioms obstruction_zero
end RankFiveCubicCoefficient
