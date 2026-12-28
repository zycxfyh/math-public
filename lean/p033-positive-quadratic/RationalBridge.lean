import PolynomialBridge
import Mathlib.Data.NNRat.Defs
namespace PositiveQuadratic
open MvPolynomial
universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {R : Type v} [CommSemiring R] {K : Type w} [CommSemiring K]
namespace System

def mapSystem (F : System (ι := ι) R) (f : R →+* K)
    (hf : Function.Injective f) : System (ι := ι) K where
  S := F.S
  l := fun i j => f (F.l i j)
  q := fun i p => f (F.q i p)
  lne := fun i j hj => by intro h; exact F.lne i j hj (hf (by simpa using h))
  qne := fun i p hp => by intro h; exact F.qne i p hp (hf (by simpa using h))

theorem coordinates_map (F : System (ι := ι) R) (f : R →+* K)
    (hf : Function.Injective f) (k : ℕ) (i : ι) :
    (F.mapSystem f hf).coordinates k i = MvPolynomial.map f (F.coordinates k i) := by
  induction k generalizing i with
  | zero => simp [coordinates]
  | succ k ih =>
    simp only [coordinates,polyStep,map_add,map_sum,map_mul,map_C,ih]
    rfl

end System

theorem nnrat_zero_sum_free : ZeroSumFree ℚ≥0 := by
  intro a b hab
  have hab' := congrArg (fun z : ℚ≥0 => (z : ℚ)) hab
  change (a : ℚ)+(b : ℚ)=0 at hab'
  have ha : 0 ≤ (a : ℚ) := NNRat.coe_nonneg a
  have hb : 0 ≤ (b : ℚ) := NNRat.coe_nonneg b
  constructor
  · apply NNRat.coe_injective
    change (a : ℚ) = 0
    linarith
  · apply NNRat.coe_injective
    change (b : ℚ) = 0
    linarith

namespace System
variable (F : System (ι := ι) ℚ≥0)
theorem nnrat_hom_injective : Function.Injective NNRat.coeHom := by intro x y h; exact NNRat.coe_injective h
abbrev rational : System (ι := ι) ℚ := F.mapSystem NNRat.coeHom nnrat_hom_injective

theorem rational_degree (k : ℕ) (i : ι) :
    (F.rational.coordinates k i).totalDegree = F.S.degrees k i := by
  rw [rational,coordinates_map,map_preserves_degree F _ nnrat_hom_injective,
    totalDegree_coordinates F nnrat_zero_sum_free]

/-- The actual rational polynomial coordinates in a locally finite
    nonnegative-coefficient quadratic map have uniform degree bound
    2^(n-1). Their characterization uses only supports. -/
theorem rational_bounded_degree (h : ∃ B : ℕ, ∀ k i, (F.rational.coordinates k i).totalDegree ≤ B) :
    ∀ k i, (F.rational.coordinates k i).totalDegree ≤ 2^(Fintype.card ι-1) := by
  simp only [F.rational_degree] at h ⊢
  exact F.S.bounded_degree_sharp_upper h

theorem rational_bounded_iff_feasible :
    (∃ B : ℕ, ∀ k i, (F.rational.coordinates k i).totalDegree ≤ B) ↔
      ∃ w : ι → ℕ, F.S.feasible w := by
  simp only [F.rational_degree]
  exact F.S.bounded_iff_feasible

#print axioms rational_degree
#print axioms rational_bounded_degree
#print axioms rational_bounded_iff_feasible
end System
end PositiveQuadratic



