import RankFiveBlockModel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace RankFiveRelationBridge
open RankFiveBlockModel
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- An explicit weight-normalized degree-five train relation is exactly
a monic cubic relation on consecutive power differences. Coefficient
a₁ is forced by the weight sum, so no polynomial-ideal API is needed. -/
theorem difference_form (x1 x2 x3 x4 x5 : V) (a4 a3 a2 : K) :
    (x5-x4)+(1+a4) • (x4-x3)+(1+a4+a3) • (x3-x2)+
      (1+a4+a3+a2) • (x2-x1) =
      x5+a4 • x4+a3 • x3+a2 • x2-(1+a4+a3+a2) • x1 := by
  module

/-- A monic cubic relation and vanishing fourth iterate force the cube
of the vector to vanish. Choose the lowest nonzero coefficient and
multiply by the required remaining power. -/
theorem cubic_relation_to_cube (T : Module.End K V) (x : V) (q2 q1 q0 : K)
    (h4 : T (T (T (T x)))=0)
    (h : T (T (T x))+q2 • T (T x)+q1 • T x+q0 • x=0) :
    T (T (T x))=0 := by
  have h5 : T (T (T (T (T x))))=0 := by rw [h4,map_zero]
  have h6 : T (T (T (T (T (T x)))))=0 := by rw [h5,map_zero]
  by_cases hq0:q0=0
  · by_cases hq1:q1=0
    · by_cases hq2:q2=0
      · simpa [hq0,hq1,hq2] using h
      · have hh := congrArg (fun z=>T z) h
        have hz : q2 • T (T (T x))=0 := by
          simpa [hq0,hq1,map_add,map_smul,h4] using hh
        exact (smul_eq_zero.mp hz).resolve_left hq2
    · have hh := congrArg (fun z=>T (T z)) h
      have hz : q1 • T (T (T x))=0 := by
        simpa [hq0,map_add,map_smul,h4,h5] using hh
      exact (smul_eq_zero.mp hz).resolve_left hq1
  · have hh := congrArg (fun z=>T (T (T z))) h
    have hz : q0 • T (T (T x))=0 := by
      simpa [map_add,map_smul,h4,h5,h6] using hh
    exact (smul_eq_zero.mp hz).resolve_left hq0

/-- The corresponding quadratic lemma on a cube-zero invariant vector. -/
theorem quadratic_relation_to_square (T : Module.End K V) (x : V) (b1 b0 : K)
    (h3 : T (T (T x))=0)
    (h : T (T x)+b1 • T x+b0 • x=0) : T (T x)=0 := by
  have h4 : T (T (T (T x)))=0 := by rw [h3,map_zero]
  by_cases hb0:b0=0
  · by_cases hb1:b1=0
    · simpa [hb0,hb1] using h
    · have hh := congrArg (fun z=>T z) h
      have hz : b1 • T (T x)=0 := by simpa [hb0,map_add,map_smul,h3] using hh
      exact (smul_eq_zero.mp hz).resolve_left hb1
  · have hh := congrArg (fun z=>T (T z)) h
    have hz : b0 • T (T x)=0 := by simpa [map_add,map_smul,h3,h4] using hh
    exact (smul_eq_zero.mp hz).resolve_left hb0

/-- Actual scalar root from the one-dimensional quotient at generator e.
Then divide the monic cubic by X−ε with explicit coefficients. -/
theorem cubic_split (T : Module.End K V) (x : V) (ε q2 q1 q0 : K)
    (hroot : ε^3+q2*ε^2+q1*ε+q0=0)
    (h : T (T (T x))+q2 • T (T x)+q1 • T x+q0 • x=0) :
    let y := T x-ε • x
    T (T y)+(q2+ε) • T y+(q1+ε*(q2+ε)) • y=0 := by
  dsimp
  have h0 : -(ε*(q1+ε*(q2+ε)))=q0 := by
    linear_combination -hroot
  calc
    _ = T (T (T x))+q2 • T (T x)+q1 • T x+
        (-(ε*(q1+ε*(q2+ε)))) • x := by
          simp only [map_add,map_sub,map_smul]
          module
    _ = 0 := by rw [h0]; exact h

/-- The coordinate left multiplication is a native endomorphism. -/
def stepL (d : Data K W) (β : K) (w : W) : Module.End K (K×W) where
  toFun := step d β w
  map_add' := by
    intro x y
    ext <;> simp [step,mul_add,add_smul,map_add] <;> abel
  map_smul' := by
    intro c x
    ext <;> simp [step,smul_eq_mul,smul_smul,smul_add,map_smul,mul_assoc,mul_left_comm]

theorem stepL_apply (d : Data K W) (β : K) (w : W) (z : K×W) :
    stepL d β w z=step d β w z := rfl

def CubicRelation (d : Data K W) (q2 q1 q0 : K) : Prop :=
  ∀β : K,∀w : W,
    let T := stepL d β w
    let x := defect d β w
    T (T (T x))+q2 • T (T x)+q1 • T x+q0 • x=0

/-- Compare the actual quotient component at x=e, a≠0 by monogenicity. -/
theorem scalar_root_of_relation (d : Data K W) (q2 q1 q0 : K)
    (ha : d.a≠0) (h : CubicRelation d q2 q1 q0) :
    d.ε^3+q2*d.ε^2+q1*d.ε+q0=0 := by
  have hh := congrArg Prod.fst (h 0 0)
  have heq : d.ε*(d.ε*(d.ε*d.a))+q2*(d.ε*(d.ε*d.a))+
      q1*(d.ε*d.a)+q0*d.a=0 := by
    simpa [stepL_apply,step,defect,alpha,smul_eq_mul] using hh
  have hmul : (d.ε^3+q2*d.ε^2+q1*d.ε+q0)*d.a=0 := by
    calc
      _ = d.ε*(d.ε*(d.ε*d.a))+q2*(d.ε*(d.ε*d.a))+
          q1*(d.ε*d.a)+q0*d.a := by ring
      _=0 := heq
  exact (mul_eq_zero.mp hmul).resolve_right ha

#print axioms difference_form
#print axioms cubic_relation_to_cube
#print axioms quadratic_relation_to_square
#print axioms cubic_split
#print axioms scalar_root_of_relation
end RankFiveRelationBridge
