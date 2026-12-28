import MonicTrain
import GraphCriterion
namespace PositiveQuadratic
open MvPolynomial Relation
def squareSupport : Support (ι := Unit) where
  L := fun _ => ∅
  Q := fun _ => {((),())}
  nonempty := by simp
def squareSystem : System (ι := Unit) ℚ≥0 where
  S := squareSupport
  l := fun _ _ => 1
  q := fun _ _ => 1
  lne := by intros; simp
  qne := by intros; simp
theorem square_cycle : ¬ squareSupport.noQuadraticCycle := by
  intro h
  exact (h () ((),()) (by simp [squareSupport])).1 Relation.ReflTransGen.refl
theorem square_unbounded :
    ¬ ∃ B : ℕ, ∀ k i, (squareSystem.rational.coordinates k i).totalDegree ≤ B := by
  intro h
  exact square_cycle (squareSystem.rational_bounded_iff_noQuadraticCycle.mp h)
theorem square_exact_growth (k : ℕ) :
    (squareSystem.rational.coordinates k ()).totalDegree = 2^k := by
  rw [squareSystem.rational_degree]
  induction k with
  | zero => simp [Support.degrees]
  | succ k ih =>
    simp [squareSystem,squareSupport,Support.degrees,Support.step,pow_succ] at *
    omega

-- Outside the sign restriction, the two-dimensional polynomial shear has
-- a genuine quadratic self-dependency but bounded iterates. Its invariant is x-y.
theorem signed_shear_step (x y k : MvPolynomial (Fin 2) ℚ) :
    (x + k*(x-y)^2 + ((x+k*(x-y)^2)-(y+k*(x-y)^2))^2,
     y + k*(x-y)^2 + ((x+k*(x-y)^2)-(y+k*(x-y)^2))^2) =
    (x+(k+1)*(x-y)^2, y+(k+1)*(x-y)^2) := by
  congr 1 <;> ring
#print axioms square_cycle
#print axioms square_unbounded
#print axioms square_exact_growth
#print axioms signed_shear_step
end PositiveQuadratic

