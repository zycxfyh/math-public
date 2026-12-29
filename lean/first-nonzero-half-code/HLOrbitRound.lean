import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Static finite-dimensional quantitative helper; no topology, compactness,
   covering-space theorem or full generalized impossibility claimed. -/
open scoped BigOperators
namespace HLHalf.Round

abbrev Vec (n:Nat) := Fin n → ℝ
def l1 {n:Nat}(x y:Vec n):ℝ:=∑ i, |x i-y i|
def signedL1 {n:Nat}(x y:Vec n):ℝ:=min (l1 x y) (l1 x (-y))
def scale {n:Nat}(h:ℝ)(x:Vec n):Vec n:=fun i=>h*x i

variable {n:Nat}

theorem l1_comm (x y:Vec n):l1 x y=l1 y x:=by
  unfold l1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

theorem l1_neg (x y:Vec n):l1 (-x) (-y)=l1 x y:=by
  unfold l1
  apply Finset.sum_congr rfl
  intro i _
  change |-x i-(-y i)|=|x i-y i|
  rw [show -x i-(-y i)= -(x i-y i) by linarith,abs_neg]

theorem l1_triangle (x y z:Vec n):l1 x z≤l1 x y+l1 y z:=by
  unfold l1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show x i-z i=(x i-y i)+(y i-z i) by linarith]
  exact abs_add_le _ _

theorem l1_nonneg (x y:Vec n):0≤l1 x y:=by
  unfold l1
  exact Finset.sum_nonneg fun i _=>abs_nonneg _

theorem l1_perturb (a b x y:Vec n):
    l1 a b≤l1 x y+l1 a x+l1 b y:=by
  have h1:=l1_triangle a x b
  have h2:=l1_triangle x y b
  rw [l1_comm y b] at h2
  linarith

-- Both alignments controlled; no oddness of the approximate representative needed.
theorem signed_perturb (a b x y:Vec n):
    signedL1 a b≤signedL1 x y+l1 a x+l1 b y:=by
  have hp:=l1_perturb a b x y
  have hn:=l1_perturb a (-b) x (-y)
  rw [l1_neg] at hn
  change min (l1 a b) (l1 a (-b))≤min (l1 x y) (l1 x (-y))+l1 a x+l1 b y
  by_cases h:l1 x y≤l1 x (-y)
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hp
  · have hh:l1 x (-y)≤l1 x y:=le_of_not_ge h
    rw [min_eq_right hh]
    exact (min_le_right _ _).trans hn

theorem signed_perturb_two (a b x y:Vec n):
    |signedL1 a b-signedL1 x y|≤l1 a x+l1 b y:=by
  have h1:=signed_perturb a b x y
  have h2:=signed_perturb x y a b
  rw [l1_comm x a,l1_comm y b] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

-- Actual positive grid mesh; rounding is total, not assumed sign-equivariant.
noncomputable def round {n:Nat}(h:ℝ)(x:Vec n):Vec n:=
  fun i=>(⌊x i/h⌋:ℝ)*h

theorem scalar_floor_error(h t:ℝ)(hh:0<h):|(⌊t/h⌋:ℝ)*h-t|≤h:=by
  have h0:=Int.sub_floor_div_mul_nonneg t hh
  have h1:=Int.sub_floor_div_mul_lt t hh
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem round_error (h:ℝ)(hh:0<h)(x:Vec n):
    l1 (round h x) x≤(n:ℝ)*h:=by
  unfold l1 round
  calc
    (∑ i:Fin n, |(⌊x i/h⌋:ℝ)*h-x i|)≤∑ _i:Fin n,h:=
      Finset.sum_le_sum fun i _=>scalar_floor_error h (x i) hh
    _=(n:ℝ)*h:=by simp [Finset.sum_const,nsmul_eq_mul]

theorem rounded_signed_two (h:ℝ)(hh:0<h)(x y:Vec n):
    |signedL1 (round h x) (round h y)-signedL1 x y|≤2*(n:ℝ)*h:=by
  have hp:=signed_perturb_two (round h x) (round h y) x y
  have hx:=round_error h hh x
  have hy:=round_error h hh y
  linarith

theorem l1_scale (h:ℝ)(hh:0≤h)(x y:Vec n):
    l1 (scale h x) (scale h y)=h*l1 x y:=by
  unfold l1 scale
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_sub,abs_mul,abs_of_nonneg hh]

theorem scale_neg (h:ℝ)(x:Vec n):-(scale h x)=scale h (-x):=by
  funext i
  change -(h*x i)=h*(-x i)
  exact (mul_neg _ _).symm

theorem signed_scale (h:ℝ)(hh:0≤h)(x y:Vec n):
    signedL1 (scale h x) (scale h y)=h*signedL1 x y:=by
  unfold signedL1
  rw [scale_neg,l1_scale h hh,l1_scale h hh]
  by_cases hc:l1 x y≤l1 x (-y)
  · rw [min_eq_left hc,min_eq_left (mul_le_mul_of_nonneg_left hc hh)]
  · have hc':l1 x (-y)≤l1 x y:=le_of_not_ge hc
    rw [min_eq_right hc',min_eq_right (mul_le_mul_of_nonneg_left hc' hh)]

-- Quantitative inequalities inherited by each scaled grid map.
-- The finite integer-to-real metric identification is the next separate bridge.
theorem rounded_grid_bounds (h c C:ℝ)(hh:0<h)(hc:0≤c)(hC:0≤C)
    (x y a b:Vec n)
    (lo:c*signedL1 (round h x) (round h y)≤l1 a b)
    (hi:l1 a b≤C*signedL1 (round h x) (round h y)):
    c*(signedL1 x y-2*(n:ℝ)*h)≤l1 a b ∧
    l1 a b≤C*(signedL1 x y+2*(n:ℝ)*h):=by
  obtain ⟨hminus,hplus⟩:=abs_le.mp (rounded_signed_two h hh x y)
  have hl:signedL1 x y-2*(n:ℝ)*h≤signedL1 (round h x) (round h y):=by linarith
  have hu:signedL1 (round h x) (round h y)≤signedL1 x y+2*(n:ℝ)*h:=by linarith
  exact ⟨(mul_le_mul_of_nonneg_left hl hc).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left hu hC)⟩

#print axioms rounded_grid_bounds
#print axioms signed_perturb_two
#print axioms scalar_floor_error
#print axioms rounded_signed_two
#print axioms signed_scale
end HLHalf.Round
