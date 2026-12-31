/- UNCOMPILED: finite matrix-sign compression from the verified bounded
integer sign system. Does not assert a polynomial-time algorithm. -/
import OPL168BoundedSystem
import OPL168IdealGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OPL168
open Matrix Finset

-- Matrix rows of either sign, switched off if the input has the opposite
-- strict sign; zero input keeps both inequalities, forcing an equality.
noncomputable def signRows {J : Type} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (y : Fin n → ℚ) :
    Matrix (Fin n ⊕ (J × Bool)) (Fin n) ℤ
  | .inl i, k => if k=i then 1 else 0
  | .inr (j,false), k => if matrixRows A j y < 0 then 0 else A j k
  | .inr (j,true), k => if 0 < matrixRows A j y then 0 else -A j k

noncomputable def signRhs {J : Type} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (y : Fin n → ℚ) :
    Fin n ⊕ (J × Bool) → ℤ
  | .inl _ => 0
  | .inr (j,false) => if 0 < matrixRows A j y then 1 else 0
  | .inr (j,true) => if matrixRows A j y < 0 then 1 else 0

theorem signRows_coord {J : Type} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (y v : Fin n → ℚ) (i : Fin n) :
    matrixRows (signRows A y) (.inl i) v = v i := by
  rw [matrixRows_apply]
  simp [Matrix.mulVec,dotProduct,signRows]

theorem signRows_pos {J : Type} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (y v : Fin n → ℚ) (j : J) :
    matrixRows (signRows A y) (.inr (j,false)) v =
      if matrixRows A j y < 0 then 0 else matrixRows A j v := by
  by_cases h : matrixRows A j y < 0
  · rw [if_pos h,matrixRows_apply]
    simp [Matrix.mulVec,dotProduct,signRows,h]
  · rw [if_neg h,matrixRows_apply,matrixRows_apply]
    simp [Matrix.mulVec,dotProduct,signRows,h]

theorem signRows_neg {J : Type} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (y v : Fin n → ℚ) (j : J) :
    matrixRows (signRows A y) (.inr (j,true)) v =
      if 0 < matrixRows A j y then 0 else -matrixRows A j v := by
  by_cases h : 0 < matrixRows A j y
  · rw [if_pos h,matrixRows_apply]
    simp [Matrix.mulVec,dotProduct,signRows,h]
  · rw [if_neg h,matrixRows_apply,matrixRows_apply]
    simp [Matrix.mulVec,dotProduct,signRows,h,neg_mul,Finset.sum_neg_distrib]

theorem finite_positive_row_scale {J : Type} [Fintype J] [DecidableEq J] (f : J → ℚ) :
    ∃ s : ℚ, 0 < s ∧ ∀ j, f j ≠ 0 → 1 ≤ s * |f j| := by
  classical
  let g : J → ℚ := fun j => (|f j|)⁻¹
  have hg (j : J) : 0 ≤ g j := inv_nonneg.mpr (abs_nonneg _)
  let s := 1 + ∑ j, g j
  have hs : 0 < s := by
    change 0 < 1 + ∑ j, g j
    have h := Finset.sum_nonneg (fun j (_ : j ∈ (univ : Finset J)) => hg j)
    linarith
  refine ⟨s,hs,?_⟩
  intro j hj
  have hm : g j ≤ ∑ i, g i :=
    Finset.single_le_sum (fun i (_ : i ∈ (univ : Finset J)) => hg i) (mem_univ j)
  have hs' : g j ≤ s := by
    change g j ≤ 1+∑ i,g i
    linarith
  have he : g j * |f j| = 1 := inv_mul_cancel₀ (abs_ne_zero.mpr hj)
  calc
    1 = g j * |f j| := he.symm
    _ ≤ s * |f j| := mul_le_mul_of_nonneg_right hs' (abs_nonneg _)

theorem bounded_preserve_matrix_signs {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ) (y : Fin n → ℚ) (C : ℤ)
    (hC : 1 ≤ C) (hA : ∀ j i, |A j i| ≤ C)
    (hy : ∀ i, 0 ≤ y i) :
    ∃ z : Fin n → ℤ,
      (∀ i, 0 ≤ z i ∧ z i ≤ (n.factorial:ℤ)*C^(n-1)) ∧
      ∀ j, SignEq (matrixRows A j y) (matrixRows A j (fun i => (z i:ℚ))) := by
  classical
  let B := signRows A y
  let b := signRhs A y
  have hB : ∀ j i, |B j i| ≤ C := by
    intro j i
    rcases j with j|⟨j,t⟩
    · change |if i=j then (1:ℤ) else 0| ≤ C
      split <;> simp_all <;> omega
    · cases t
      · change |if matrixRows A j y < 0 then (0:ℤ) else A j i| ≤ C
        split <;> simp_all <;> omega
      · change |if 0 < matrixRows A j y then (0:ℤ) else -A j i| ≤ C
        split <;> simp_all <;> omega
  have hb : ∀ j, b j=0 ∨ b j=1 := by
    intro j
    rcases j with j|⟨j,t⟩
    · exact Or.inl rfl
    · cases t <;> simp only [b,signRhs] <;> split <;> simp
  have hc : HasCoordinateRows (matrixRows B) (fun j => (b j:ℚ)) :=
    fun i => ⟨.inl i,rfl,fun v => signRows_coord A y v i⟩
  obtain ⟨s,hs,hscale⟩ := finite_positive_row_scale (fun j => matrixRows A j y)
  let v := s • y
  have hv (j : J) : matrixRows A j v = s * matrixRows A j y := by
    change matrixRows A j (s • y) = _
    rw [map_smul]
    rfl
  have hf : ∃ v, FeasibleRows (matrixRows B) (fun j => (b j:ℚ)) v := by
    refine ⟨v,?_⟩
    intro j
    rcases j with i|⟨j,t⟩
    · change (0:ℚ) ≤ matrixRows (signRows A y) (.inl i) v
      rw [signRows_coord]
      exact mul_nonneg hs.le (hy i)
    · cases t
      · change (Int.cast (signRhs A y (.inr (j,false))) : ℚ) ≤
          matrixRows (signRows A y) (.inr (j,false)) v
        rw [signRows_pos,hv]
        rcases lt_trichotomy (matrixRows A j y) 0 with h|h|h
        · simp [signRhs,h,not_lt_of_ge h.le]
        · simp [signRhs,h]
        · have hh:= hscale j (ne_of_gt h)
          rw [abs_of_pos h] at hh
          simpa [signRhs,h,not_lt_of_ge h.le] using hh
      · change (Int.cast (signRhs A y (.inr (j,true))) : ℚ) ≤
          matrixRows (signRows A y) (.inr (j,true)) v
        rw [signRows_neg,hv]
        rcases lt_trichotomy (matrixRows A j y) 0 with h|h|h
        · have hh := hscale j (ne_of_lt h)
          rw [abs_of_neg h] at hh
          simpa [signRhs,h,not_lt_of_ge h.le,mul_neg] using hh
        · simp [signRhs,h]
        · simp [signRhs,h,not_lt_of_ge h.le]
  obtain ⟨z,hz,h⟩ := bounded_sign_system B b C hC hB hb hc hf
  let w : Fin n → ℚ := fun i => (z i:ℚ)
  have hw (j) : (b j:ℚ) ≤ matrixRows B j w := by
    have hh : ((b j:ℤ):ℚ) ≤ ((B *ᵥ z) j:ℚ) := by exact_mod_cast h j
    rw [matrixRows_apply]
    let r : ℤ →+* ℚ := Int.castRingHom ℚ
    change (b j:ℚ) ≤ ((B.map r) *ᵥ (r ∘ z)) j
    rw [← r.map_mulVec]
    exact hh
  refine ⟨z,hz,fun j => ?_⟩
  have hp := hw (.inr (j,false))
  have hn := hw (.inr (j,true))
  change (Int.cast (signRhs A y (.inr (j,false))) : ℚ) ≤
    matrixRows (signRows A y) (.inr (j,false)) w at hp
  change (Int.cast (signRhs A y (.inr (j,true))) : ℚ) ≤
    matrixRows (signRows A y) (.inr (j,true)) w at hn
  rw [signRows_pos] at hp
  rw [signRows_neg] at hn
  change SignEq (matrixRows A j y) (matrixRows A j w)
  rcases lt_trichotomy (matrixRows A j y) 0 with h0|h0|h0
  · have hh : matrixRows A j w < 0 := by
      simp [signRhs,h0,not_lt_of_ge h0.le] at hn
      linarith
    simp [SignEq,h0,hh,ne_of_lt h0,ne_of_lt hh,not_lt_of_ge h0.le,not_lt_of_ge hh.le]
  · have he : matrixRows A j w = 0 := by
      simp [signRhs,h0] at hp hn
      linarith
    simp [SignEq,h0,he]
  · have hh : 0 < matrixRows A j w := by
      simp [signRhs,h0,not_lt_of_ge h0.le] at hp
      linarith
    simp [SignEq,h0,hh,ne_of_gt h0,ne_of_gt hh,not_lt_of_ge h0.le,not_lt_of_ge hh.le]

end OPL168
