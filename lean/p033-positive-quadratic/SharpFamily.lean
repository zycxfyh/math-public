import BaricBridge
namespace PositiveQuadratic
open MvPolynomial

def predIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩

def chainSupport (n : ℕ) : Support (ι := Fin n) where
  L := fun i => if i.val=0 then {i} else ∅
  Q := fun i => if i.val=0 then ∅ else {(predIndex i,predIndex i)}
  nonempty := by intro i; split_ifs <;> simp

def chainSystem (n : ℕ) : System (ι := Fin n) ℚ≥0 where
  S := chainSupport n
  l := fun _ _ => 1
  q := fun _ _ => 1
  lne := by intros; simp
  qne := by intros; simp

theorem chain_degree_formula (n k : ℕ) (i : Fin n) :
    (chainSupport n).degrees k i = 2 ^ min k i.val := by
  induction k generalizing i with
  | zero => simp [Support.degrees]
  | succ k ih =>
    by_cases h : i.val = 0
    · rw [Support.degrees,Support.step]
      have hL : (chainSupport n).L i = {i} := by simp [chainSupport,h]
      have hQ : (chainSupport n).Q i = ∅ := by simp [chainSupport,h]
      simp [hL,hQ,ih,h]
    · have he : min (k+1) i.val = min k (predIndex i).val + 1 := by
        simp only [predIndex]
        omega
      rw [Support.degrees,Support.step]
      have hL : (chainSupport n).L i = ∅ := by simp [chainSupport,h]
      have hQ : (chainSupport n).Q i = {(predIndex i,predIndex i)} := by simp [chainSupport,h]
      simp [hL,hQ,ih,he,pow_succ]
      omega

theorem chain_bound_and_sharp (n : ℕ) (hn : 0 < n) :
    (∀ k i, ((chainSystem n).rational.coordinates k i).totalDegree ≤ 2^(n-1)) ∧
      ∃ k i, ((chainSystem n).rational.coordinates k i).totalDegree = 2^(n-1) := by
  constructor
  · intro k i
    rw [System.rational_degree]
    change (chainSupport n).degrees k i ≤ _
    rw [chain_degree_formula]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨n-1,⟨n-1,by omega⟩,?_⟩
    rw [System.rational_degree]
    change (chainSupport n).degrees (n-1) ⟨n-1,by omega⟩ = _
    simp [chain_degree_formula]

theorem chain_coordinate_succ (n k : ℕ) (i : Fin n) :
    (chainSystem n).rational.coordinates (k+1) i =
      if i.val=0 then (chainSystem n).rational.coordinates k i
      else ((chainSystem n).rational.coordinates k (predIndex i))^2 := by
  by_cases h : i.val=0
  · simp [System.coordinates,System.polyStep,System.rational,System.mapSystem,chainSystem,chainSupport,h]
  · simp [System.coordinates,System.polyStep,System.rational,System.mapSystem,chainSystem,chainSupport,h,pow_two]

theorem chain_first_const (n k : ℕ) (i : Fin n) (hi : i.val=0) :
    (chainSystem n).rational.coordinates (k+1) i =
    (chainSystem n).rational.coordinates k i := by
  simp [chain_coordinate_succ,hi]

theorem chain_coordinates_stable (n k : ℕ) (i : Fin n) (h : i.val ≤ k) :
    (chainSystem n).rational.coordinates (k+1) i =
      (chainSystem n).rational.coordinates k i := by
  induction k generalizing i with
  | zero => exact chain_first_const n 0 i (by omega)
  | succ k ih =>
    by_cases hz : i.val=0
    · exact chain_first_const n (k+1) i hz
    · rw [chain_coordinate_succ,chain_coordinate_succ,if_neg hz,if_neg hz,
        ih (predIndex i) (by simp only [predIndex]; omega)]

/-- Explicit plenary train identity for the sharp family. We use zero-based
    iteration indexing, so this identity is x^[n+1]=x^[n]. -/
theorem chain_plenary_identity (n : ℕ) (hn : 0 < n) (u : Fin n → ℚ) :
    (chainSystem n).plenary u n = (chainSystem n).plenary u (n-1) := by
  rw [System.plenary_eq_coordinates,System.plenary_eq_coordinates]
  apply Prod.ext
  · rfl
  · funext i
    have h := chain_coordinates_stable n (n-1) i (by omega)
    rw [Nat.sub_add_cancel hn] at h
    exact congrArg (eval u) h

namespace System
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def principal (F : System (ι := ι) ℚ≥0) (u : ι → ℚ) : ℕ → BaricSpace ι
  | 0 => (1,u)
  | k+1 => F.baricMul (principal F u k) (1,u)

theorem principal_weight_one (F : System (ι := ι) ℚ≥0) (u : ι → ℚ) (k : ℕ) :
    (F.principal u k).1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [principal,weight_mul,ih]
end System

theorem chain_principal_succ (n k : ℕ) (u : Fin n → ℚ) (i : Fin n) :
    ((chainSystem n).principal u (k+1)).2 i =
      if i.val=0 then (((chainSystem n).principal u k).2 i+u i)/2
      else ((chainSystem n).principal u k).2 (predIndex i)*u (predIndex i) := by
  by_cases h : i.val=0 <;>
    simp [System.principal,System.baricMul,System.rational,System.mapSystem,
      chainSystem,chainSupport,h,System.principal_weight_one] <;> ring

theorem chain_principal_first (n k : ℕ) (u : Fin n → ℚ) (i : Fin n) (hi : i.val=0) :
    ((chainSystem n).principal u k).2 i = u i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chain_principal_succ,if_pos hi,ih]
    ring

theorem chain_principal_stable (n k : ℕ) (u : Fin n → ℚ) (i : Fin n) (h : i.val ≤ k) :
    ((chainSystem n).principal u (k+1)).2 i =
      ((chainSystem n).principal u k).2 i := by
  induction k generalizing i with
  | zero =>
    rw [chain_principal_first n 1 u i (by omega),chain_principal_first n 0 u i (by omega)]
  | succ k ih =>
    by_cases hz : i.val=0
    · rw [chain_principal_first n (k+2) u i hz,chain_principal_first n (k+1) u i hz]
    · rw [chain_principal_succ,chain_principal_succ,if_neg hz,if_neg hz,
        ih (predIndex i) (by simp only [predIndex]; omega)]

/-- Principal train identity x^(n+1)=x^n for the same sharp family.
    Thus the family belongs to both classes, not just plenary maps. -/
theorem chain_principal_identity (n : ℕ) (hn : 0 < n) (u : Fin n → ℚ) :
    (chainSystem n).principal u n = (chainSystem n).principal u (n-1) := by
  apply Prod.ext
  · simp [System.principal_weight_one]
  · funext i
    have h := chain_principal_stable n (n-1) u i (by omega)
    rw [Nat.sub_add_cancel hn] at h
    exact h
#print axioms chain_bound_and_sharp
#print axioms chain_plenary_identity
#print axioms chain_principal_identity
end PositiveQuadratic


