/- UNCOMPILED OPL168: compose the four separately verified algebraic stages.
This is a finite sign-system certificate, not the geometric encoding or an LP solver. -/
import OPL168ActiveMax
import OPL168SelectRows
import OPL168IntegerBound
import Mathlib.Tactic.Linarith

namespace OPL168
open Matrix Finset

-- Each row is the actual matrix linear functional, not an arbitrary oracle.
noncomputable def matrixRows {J : Type*} {n : ℕ}
    (A : Matrix J (Fin n) ℤ) : J → (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  fun j => (LinearMap.proj j).comp (A.map fun a : ℤ => (a : ℚ)).mulVecLin

theorem matrixRows_apply {J : Type*} {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (j : J) (y : Fin n → ℚ) :
    matrixRows A j y = ((A.map fun a : ℤ => (a : ℚ)) *ᵥ y) j := by
  rfl

theorem bounded_sign_system {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (b : J → ℤ) (C : ℤ)
    (hC : 1 ≤ C) (hA : ∀ j i, |A j i| ≤ C)
    (hb : ∀ j, b j = 0 ∨ b j = 1)
    (hc : HasCoordinateRows (matrixRows A) (fun j => (b j : ℚ)))
    (hf : ∃ y, FeasibleRows (matrixRows A) (fun j => (b j : ℚ)) y) :
    ∃ z : Fin n → ℤ,
      (∀ i, 0 ≤ z i ∧ z i ≤ (n.factorial : ℤ) * C^(n-1)) ∧
      ∀ j, b j ≤ (A *ᵥ z) j := by
  classical
  let R := matrixRows A
  let bq : J → ℚ := fun j => (b j : ℚ)
  obtain ⟨y,hy,hs⟩ := exists_active_separating R bq hc hf
  let S := {j : J // j ∈ activeRows R bq y}
  letI : Fintype S := Fintype.ofFinite S
  let AS : Matrix S (Fin n) ℤ := A.submatrix Subtype.val id
  have hker : ∀ d : Fin n → ℚ, (AS.map fun a : ℤ => (a : ℚ)) *ᵥ d = 0 → d = 0 := by
    intro d hd
    apply hs d
    intro j hj
    have he := congrFun hd (⟨j,hj⟩ : S)
    change ((A.map fun a : ℤ => (a : ℚ)) *ᵥ d) j = 0 at he
    exact he
  obtain ⟨r,hdet⟩ := select_nonsingular_rows AS hker
  let B := AS.submatrix r id
  let c : Fin n → ℤ := fun j => b (r j).val
  have hB : ∀ i k, |B i k| ≤ C := fun i k => hA (r i).val k
  have hc1 : ∀ i, |c i| ≤ 1 := by
    intro i
    rcases hb (r i).val with h | h <;> simp [c,h]
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i
    obtain ⟨j,hbj,hj⟩ := hc i
    have h := hy j
    change bq j ≤ R j y at h
    change bq j = 0 at hbj
    change ∀ x, R j x = x i at hj
    rw [hbj,hj y] at h
    exact h
  have hsys : (B.map fun a : ℤ => (a : ℚ)) *ᵥ y = fun i => (c i : ℚ) := by
    funext i
    have he : R (r i).val y = bq (r i).val := (mem_filter.mp (r i).property).2
    exact he
  obtain ⟨z,hz,hscale,_⟩ := bounded_integer_scale B c y C (by omega) hB hc1 hdet hy0 hsys
  refine ⟨z,hz,?_⟩
  have hdet1 : (1:ℤ) ≤ |B.det| := by
    have hp : 0 < |B.det| := abs_pos.mpr (show B.det ≠ 0 from hdet)
    omega
  have hq : (1:ℚ) ≤ |(B.det : ℚ)| := by exact_mod_cast hdet1
  intro j
  have hvec : (fun i => (z i : ℚ)) = |(B.det : ℚ)| • y := by
    funext i
    exact hscale i
  have hlin : R j (fun i => (z i : ℚ)) = |(B.det : ℚ)| * R j y := by
    rw [hvec,map_smul] <;> rfl
  have hbj : 0 ≤ bq j := by
    rcases hb j with h | h <;> simp [bq,h]
  have hrow : bq j ≤ R j (fun i => (z i : ℚ)) := by
    rw [hlin]
    calc
      bq j = 1 * bq j := by simp
      _ ≤ |(B.det : ℚ)| * bq j := mul_le_mul_of_nonneg_right hq hbj
      _ ≤ _ := mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
  change (b j : ℚ) ≤ ((A.map fun a : ℤ => (a : ℚ)) *ᵥ (fun i => (z i : ℚ))) j at hrow
  let castR : ℤ →+* ℚ := Int.castRingHom ℚ
  have hm : ((A *ᵥ z) j : ℚ) = ((A.map fun a : ℤ => (a : ℚ)) *ᵥ (fun i => (z i : ℚ))) j := by
    change castR ((A *ᵥ z) j) = _
    rw [castR.map_mulVec] <;> rfl
  rw [← hm] at hrow
  exact_mod_cast hrow

end OPL168
