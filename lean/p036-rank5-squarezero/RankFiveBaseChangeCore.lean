import RankFiveAffineRelation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

namespace RankFiveBaseChangeCore
open RankFiveAffineRelation
universe u v u' v'
variable {K : Type u} [Field K]
variable {R : Type v} [Ring R] [Algebra K R]

@[ext] structure Coeffs (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R

def evalC (C : Coeffs R) (t : K) : R :=
  C.c0+t • C.c1+t^2 • C.c2+t^3 • C.c3+t^4 • C.c4

def zeroC : Coeffs R := ⟨0,0,0,0,0⟩

/-- Finite exact coefficient extraction valid even in characteristic 5:
0,±1,±2 suffice, and no field-size/census or interpolation package. -/
theorem zero_coeffs (C : Coeffs R) (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (h : ∀t : K,evalC C t=0) : C=zeroC := by
  have h0 : C.c0=0 := by simpa [evalC] using h 0
  have h12 : (12:K)≠0 := by
    convert mul_ne_zero (mul_ne_zero hTwo hTwo) hThree using 1 <;> norm_num
  have h24 : (24:K)≠0 := by
    convert mul_ne_zero hTwo h12 using 1 <;> norm_num
  have h3s : (12:K) • C.c3=0 := by
    calc
      _=evalC C (2:K)-evalC C (-2:K)-(2:K) • (evalC C (1:K)-evalC C (-1:K)) := by
        simp only [evalC]
        module
      _=0 := by rw [h 2,h (-2),h 1,h (-1)]; simp
  have h3 := (smul_eq_zero.mp h3s).resolve_left h12
  have h4s : (24:K) • C.c4=0 := by
    calc
      _=evalC C (2:K)+evalC C (-2:K)-(4:K) • (evalC C (1:K)+evalC C (-1:K)) := by
        simp only [evalC,h0,zero_add]
        module
      _=0 := by rw [h 2,h (-2),h 1,h (-1)]; simp
  have h4 := (smul_eq_zero.mp h4s).resolve_left h24
  have h1s : (2:K) • C.c1=0 := by
    calc
      _=evalC C (1:K)-evalC C (-1:K) := by
        simp [evalC,h0,h3] <;> module
      _=0 := by rw [h 1,h (-1),sub_zero]
  have h1 := (smul_eq_zero.mp h1s).resolve_left hTwo
  have h2s : (2:K) • C.c2=0 := by
    calc
      _=evalC C (1:K)+evalC C (-1:K) := by
        simp [evalC,h0,h1,h3,h4] <;> module
      _=0 := by rw [h 1,h (-1),add_zero]
  have h2 := (smul_eq_zero.mp h2s).resolve_left hTwo
  ext <;> simp [zeroC,h0,h1,h2,h3,h4]

def p0 (B : R) (b1 b0 : K) : R:=B*B+b1 • B+b0 • 1
def p1 (A B : R) (b1 : K) : R:=B*A+A*B+b1 • A
def p2 (A : R) : R:=A*A
def r0 (A B : R) (a ε : K) : R:=a • A+(B-ε • 1)*((2:K) • B-1)
def r1 (A B : R) : R:=(2:K) • (A*B+B*A-A)
def r2 (A : R) : R:=(2:K) • (A*A)

def relationExpr (A B : R) (a ε b1 b0 β : K) : R :=
  let T:=B+β • A
  (T*T+b1 • T+b0 • 1)*
    ((a+(2*ε-1)*β) • A+(T-ε • 1)*((2:K) • T-1))

def relationCoeffs (A B : R) (a ε b1 b0 : K) : Coeffs R :=
  ⟨p0 B b1 b0*r0 A B a ε,
   p0 B b1 b0*r1 (K:=K) A B+p1 A B b1*r0 A B a ε,
   p0 B b1 b0*r2 (K:=K) A+p1 A B b1*r1 (K:=K) A B+p2 A*r0 A B a ε,
   p1 A B b1*r2 (K:=K) A+p2 A*r1 (K:=K) A B,
   p2 A*r2 (K:=K) A⟩

theorem quad_expand (A B : R) (b1 b0 β : K) :
    (B+β • A)*(B+β • A)+b1 • (B+β • A)+b0 • 1=
      p0 B b1 b0+β • p1 A B b1+β^2 • p2 A := by
  simp only [p0,p1,p2,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,smul_smul]
  module

theorem cross_expand (A B : R) (a ε β : K) :
    (a+(2*ε-1)*β) • A+((B+β • A)-ε • 1)*((2:K) • (B+β • A)-1)=
      r0 A B a ε+β • r1 (K:=K) A B+β^2 • r2 (K:=K) A := by
  simp only [r0,r1,r2,sub_eq_add_neg,add_mul,mul_add,mul_neg,neg_mul,one_mul,mul_one,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,add_smul,smul_neg,neg_smul,smul_smul]
  module

theorem relation_expand (A B : R) (a ε b1 b0 β : K) :
    relationExpr A B a ε b1 b0 β=evalC (relationCoeffs A B a ε b1 b0) β := by
  dsimp only [relationExpr]
  rw [quad_expand,cross_expand]
  simp only [relationCoeffs,evalC,add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    smul_add,smul_smul]
  module

theorem relation_coeffs_zero (A B : R) (a ε b1 b0 : K) (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (h : ∀β : K,relationExpr A B a ε b1 b0 β=0) :
    relationCoeffs A B a ε b1 b0=zeroC := by
  apply zero_coeffs _ hTwo hThree
  intro β
  rw [←relation_expand,h]

variable {L : Type u'} [Field L] {S : Type v'} [Ring S] [Algebra L S]
def mapC (f : R→+*S) (C : Coeffs R) : Coeffs S :=
  ⟨f C.c0,f C.c1,f C.c2,f C.c3,f C.c4⟩

theorem map_coeffs (φ : K→+*L) (f : R→+*S)
    (hf : ∀c : K,∀x : R,f (c • x)=φ c • f x)
    (A B : R) (a ε b1 b0 : K) :
    mapC f (relationCoeffs A B a ε b1 b0)=
      relationCoeffs (f A) (f B) (φ a) (φ ε) (φ b1) (φ b0) := by
  have hφ2 : φ (2:K)=(2:L) := by
    rw [show (2:K)=1+1 by ring]
    simp only [map_add,map_one]
    ring
  ext <;> simp [mapC,relationCoeffs,p0,p1,p2,r0,r1,r2,hf,hφ2]

/-- This is the whole base-change invariant: any scalar-compatible ring
homomorphism of endomorphism algebras transports the polynomial relation
to *every* scalar of the field extension, not just the embedded K. -/
theorem relation_base_change (φ : K→+*L) (f : R→+*S)
    (hf : ∀c : K,∀x : R,f (c • x)=φ c • f x)
    (A B : R) (a ε b1 b0 : K) (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (h : ∀β : K,relationExpr A B a ε b1 b0 β=0) :
    ∀γ : L, relationExpr (f A) (f B) (φ a) (φ ε) (φ b1) (φ b0) γ=0 := by
  have hc:=congrArg (mapC f) (relation_coeffs_zero A B a ε b1 b0 hTwo hThree h)
  rw [map_coeffs φ f hf] at hc
  intro γ
  rw [relation_expand,hc]
  simp [mapC,zeroC,evalC]

#print axioms zero_coeffs
#print axioms quad_expand
#print axioms cross_expand
#print axioms relation_expand
#print axioms relation_coeffs_zero
#print axioms map_coeffs
#print axioms relation_base_change
end RankFiveBaseChangeCore
