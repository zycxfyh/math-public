import RationalBridge
namespace PositiveQuadratic
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
abbrev BaricSpace (ι : Type u) := ℚ × (ι → ℚ)

namespace System
variable (F : System (ι := ι) ℚ≥0)

noncomputable def baricMul (x y : BaricSpace ι) : BaricSpace ι :=
  (x.1*y.1, fun i =>
    (∑ j ∈ F.S.L i, (F.rational.l i j / 2) * (x.1*y.2 j+y.1*x.2 j)) +
    (∑ p ∈ F.S.Q i, (F.rational.q i p / 2) *
      (x.2 p.1*y.2 p.2+y.2 p.1*x.2 p.2)))

theorem baricMul_comm (x y : BaricSpace ι) : F.baricMul x y = F.baricMul y x := by
  apply Prod.ext
  · simp [baricMul,mul_comm]
  · funext i
    unfold baricMul
    simp only
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · apply Finset.sum_congr rfl
      intro p hp
      ring

theorem baricMul_add_left (x y z : BaricSpace ι) :
    F.baricMul (x+y) z = F.baricMul x z + F.baricMul y z := by
  apply Prod.ext
  · simp [baricMul,add_mul]
  · funext i
    simp only [baricMul,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    rw [add_add_add_comm]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · apply Finset.sum_congr rfl
      intro p hp
      ring

theorem baricMul_smul_left (a : ℚ) (x y : BaricSpace ι) :
    F.baricMul (a • x) y = a • F.baricMul x y := by
  apply Prod.ext
  · simp [baricMul,smul_eq_mul,mul_assoc]
  · funext i
    change (∑ j ∈ F.S.L i, (F.rational.l i j / 2) * ((a*x.1)*y.2 j+y.1*(a*x.2 j))) +
      (∑ p ∈ F.S.Q i, (F.rational.q i p / 2) * ((a*x.2 p.1)*y.2 p.2+y.2 p.1*(a*x.2 p.2))) =
      a * ((∑ j ∈ F.S.L i, (F.rational.l i j / 2) * (x.1*y.2 j+y.1*x.2 j)) +
      (∑ p ∈ F.S.Q i, (F.rational.q i p / 2) * (x.2 p.1*y.2 p.2+y.2 p.1*x.2 p.2)))
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · apply Finset.sum_congr rfl
      intro p hp
      ring

theorem baricMul_add_right (x y z : BaricSpace ι) :
    F.baricMul x (y+z) = F.baricMul x y + F.baricMul x z := by
  rw [baricMul_comm,baricMul_add_left,baricMul_comm F y x,baricMul_comm F z x]

theorem baricMul_smul_right (a : ℚ) (x y : BaricSpace ι) :
    F.baricMul x (a • y) = a • F.baricMul x y := by
  rw [baricMul_comm,baricMul_smul_left,baricMul_comm F y x]

theorem weight_mul (x y : BaricSpace ι) :
    (F.baricMul x y).1 = x.1*y.1 := rfl

theorem weight_one_idempotent :
    F.baricMul ((1,0) : BaricSpace ι) (1,0) = (1,0) := by
  apply Prod.ext
  · simp [baricMul]
  · funext i
    simp [baricMul]

/-- The conventional weight-one squaring coordinate map e+u ↦ e+Φ(u). -/
theorem square_weight_one (u : ι → ℚ) :
    F.baricMul ((1,u) : BaricSpace ι) (1,u) =
      (1,fun i => eval u (F.rational.coordinates 1 i)) := by
  apply Prod.ext
  · simp [baricMul]
  · funext i
    simp only [baricMul,coordinates,polyStep,map_add,map_sum,map_mul,eval_C,eval_X]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      ring
    · apply Finset.sum_congr rfl
      intro p hp
      ring

noncomputable def plenary (F : System (ι := ι) ℚ≥0) (u : ι → ℚ) : ℕ → BaricSpace ι
  | 0 => (1,u)
  | k+1 => F.baricMul (plenary F u k) (plenary F u k)

theorem plenary_eq_coordinates (u : ι → ℚ) (k : ℕ) :
    F.plenary u k = (1,fun i => eval u (F.rational.coordinates k i)) := by
  induction k with
  | zero => simp [plenary,coordinates]
  | succ k ih =>
    rw [plenary,ih,square_weight_one]
    apply Prod.ext
    · rfl
    · funext i
      simp only [coordinates,polyStep,map_add,map_sum,map_mul,eval_C,eval_X]

#print axioms baricMul_comm
#print axioms baricMul_add_left
#print axioms baricMul_smul_left
#print axioms weight_one_idempotent
#print axioms square_weight_one
#print axioms plenary_eq_coordinates
end System
end PositiveQuadratic


