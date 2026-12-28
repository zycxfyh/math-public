import GraphCriterion
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
namespace PositiveQuadratic
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace System
variable (F : System (ι := ι) ℚ≥0)

/-- An exact polynomial identity for bounded-degree squaring sequences:
    a nonzero finite linear combination of actual weight-one plenary
    powers vanishes for every initial weight-one vector. Since the
    coefficient field is Q, the largest nonzero coefficient may be
    normalized to one, giving the train identity. -/
theorem plenary_relation_of_bounded
    (h : ∃ B : ℕ, ∀ k i, (F.rational.coordinates k i).totalDegree ≤ B) :
    ∃ (s : Finset ℕ) (c : ℕ → ℚ), (∃ k ∈ s, c k ≠ 0) ∧
      ∀ u : ι → ℚ, ∑ k ∈ s, c k • F.plenary u k = 0 := by
  classical
  obtain ⟨B,hB⟩ := h
  let T := MvPolynomial.restrictTotalDegree ι ℚ B
  let V := ℚ × (ι → T)
  let v (k : ℕ) : V := (1, fun i =>
    ⟨F.rational.coordinates k i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hB k i)⟩)
  have hn : ¬ LinearIndependent ℚ v := Module.Finite.not_linearIndependent_of_infinite v
  obtain ⟨s,c,hs,k,hk,hc⟩ := not_linearIndependent_iff.mp hn
  refine ⟨s,c,⟨k,hk,hc⟩,?_⟩
  intro u
  let L : V →ₗ[ℚ] BaricSpace ι :=
    { toFun := fun z => (z.1,fun i => eval u ((z.2 i : T) : MvPolynomial ι ℚ))
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · funext i
          change eval u (((((x.2 i : T)+(y.2 i : T))) : T) : MvPolynomial ι ℚ) =
            eval u ((x.2 i : T) : MvPolynomial ι ℚ)+eval u ((y.2 i : T) : MvPolynomial ι ℚ)
          simp
      map_smul' := by
        intro a x
        apply Prod.ext
        · rfl
        · funext i
          change eval u (((a • (x.2 i : T)) : T) : MvPolynomial ι ℚ) =
            a * eval u ((x.2 i : T) : MvPolynomial ι ℚ)
          simp [Algebra.smul_def] }
  have hv (k : ℕ) : L (v k) = F.plenary u k := by
    rw [F.plenary_eq_coordinates]
    rfl
  have hz := congrArg L hs
  simp only [map_sum,map_smul,map_zero,hv] at hz
  exact hz

theorem plenary_relation_of_noQuadraticCycle (h : F.S.noQuadraticCycle) :
    ∃ (s : Finset ℕ) (c : ℕ → ℚ), (∃ k ∈ s, c k ≠ 0) ∧
      ∀ u : ι → ℚ, ∑ k ∈ s, c k • F.plenary u k = 0 :=
  F.plenary_relation_of_bounded (F.rational_bounded_iff_noQuadraticCycle.mpr h)
#print axioms plenary_relation_of_bounded
#print axioms plenary_relation_of_noQuadraticCycle
end System
end PositiveQuadratic


