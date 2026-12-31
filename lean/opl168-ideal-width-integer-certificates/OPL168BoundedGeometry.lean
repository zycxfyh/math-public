/- UNCOMPILED literal fixed-integer-x pair/triple geometry matrix.
Uses verified generic bounded sign certificate and native drawing predicate. -/
import OPL168MatrixSigns

namespace OPL168
open Matrix Finset

abbrev GeometryRow (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)

def pairCoeff {n : ℕ} (a b i : Fin n) : ℤ :=
  (if i=b then 1 else 0) - (if i=a then 1 else 0)

-- Include repeated index rows explicitly as zero, because their areas vanish.
def triCoeff {n : ℕ} (x : Fin n → ℤ) (a b c i : Fin n) : ℤ :=
  if a=b ∨ a=c ∨ b=c then 0 else
    if i=a then x c-x b else if i=b then x a-x c else if i=c then x b-x a else 0

def geometryRows {n : ℕ} (x : Fin n → ℤ) : Matrix (GeometryRow n) (Fin n) ℤ
  | .inl (a,b), i => pairCoeff a b i
  | .inr (a,b,c), i => triCoeff x a b c i

theorem pair_row_eval {n : ℕ} (x : Fin n → ℤ) (y : Fin n → ℚ) (a b : Fin n) :
    matrixRows (geometryRows x) (.inl (a,b)) y = y b-y a := by
  rw [matrixRows_apply]
  change (∑ i : Fin n, ((pairCoeff a b i:ℤ):ℚ)*y i) = _
  simp [pairCoeff,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem triple_row_eval {n : ℕ} (x : Fin n → ℤ) (y : Fin n → ℚ)
    (a b c : Fin n) :
    matrixRows (geometryRows x) (.inr (a,b,c)) y =
      orient ((x a:ℚ),y a) ((x b:ℚ),y b) ((x c:ℚ),y c) := by
  rw [matrixRows_apply]
  change (∑ i : Fin n, ((triCoeff x a b c i:ℤ):ℚ)*y i) = _
  by_cases h : a=b ∨ a=c ∨ b=c
  · rcases h with h|h|h
    · subst b; simp [triCoeff,orient]
    · subst c; simp [triCoeff,orient]
    · subst c; simp [triCoeff,orient] <;> ring
  · have hab : a≠b := fun e => h (Or.inl e)
    have hac : a≠c := fun e => h (Or.inr (Or.inl e))
    have hbc : b≠c := fun e => h (Or.inr (Or.inr e))
    have he (i : Fin n) :
        ((triCoeff x a b c i:ℤ):ℚ)*y i =
        (if i=a then (((x c:ℚ)-(x b:ℚ))*y i) else 0) +
        (if i=b then (((x a:ℚ)-(x c:ℚ))*y i) else 0) +
        (if i=c then (((x b:ℚ)-(x a:ℚ))*y i) else 0) := by
      by_cases ha : i=a
      · subst i
        simp [triCoeff,hab,hac,hbc]
      · by_cases hb : i=b
        · subst i
          simp [triCoeff,hab,hab.symm,hac,hbc]
        · by_cases hc : i=c
          · subst i
            simp [triCoeff,hab,hac,hac.symm,hbc,hbc.symm]
          · simp [triCoeff,hab,hac,hbc,ha,hb,hc]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold orient
    ring

theorem geometry_rows_bound {n : ℕ} (x : Fin n → ℤ) (C : ℤ)
    (hC : 1≤C) (hx : ∀ i j, |x i-x j|≤C) :
    ∀ j i, |geometryRows x j i|≤C := by
  intro j i
  rcases j with ⟨a,b⟩|⟨a,b,c⟩
  · change |pairCoeff a b i|≤C
    unfold pairCoeff
    split <;> split <;> simp_all <;> omega
  · change |triCoeff x a b c i|≤C
    unfold triCoeff
    split
    · simp; omega
    · split
      · exact hx c b
      · split
        · exact hx a c
        · split
          · exact hx b a
          · simp; omega

-- Nonnegative initial rational y suffices; no integrality of y required.
-- x has genuine integer coefficients, bounded pairwise by C.
theorem fixed_x_bounded_signs {n : ℕ} (x : Fin n → ℤ) (y : Fin n → ℚ) (C : ℤ)
    (hC : 1≤C) (hx : ∀ i j, |x i-x j|≤C) (hy : ∀ i,0≤y i) :
    ∃ z : Fin n → ℤ, (∀ i,0≤z i ∧ z i≤(n.factorial:ℤ)*C^(n-1)) ∧
      (∀ i j, SignEq (y j-y i) ((z j:ℚ)-(z i:ℚ))) ∧
      (∀ i j k, SignEq (orient ((x i:ℚ),y i) ((x j:ℚ),y j) ((x k:ℚ),y k))
        (orient ((x i:ℚ),(z i:ℚ)) ((x j:ℚ),(z j:ℚ)) ((x k:ℚ),(z k:ℚ)))) := by
  obtain ⟨z,hz,hs⟩ := bounded_preserve_matrix_signs (geometryRows x) y C hC
    (geometry_rows_bound x C hC hx) hy
  refine ⟨z,hz,?_,?_⟩
  · intro i j
    simpa only [pair_row_eval] using hs (.inl (i,j))
  · intro i j k
    simpa only [triple_row_eval] using hs (.inr (i,j,k))

-- A rational input drawing with integer horizontal coordinates and a known
-- finite height normalization has a bounded integral vertical witness.
theorem bounded_ideal_geometry {n : ℕ}
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (x : Fin n → ℤ) (y : Fin n → ℚ) (C : ℤ)
    (hC : 1≤C) (hx : ∀ i j, |x i-x j|≤C) (hy : ∀ i,0≤y i)
    (h : GeometricIdeal parent before (fun i => (x i:ℚ)) y) :
    ∃ z : Fin n → ℤ, (∀ i,0≤z i ∧ z i≤(n.factorial:ℤ)*C^(n-1)) ∧
      GeometricIdeal parent before (fun i => (x i:ℚ)) (fun i => (z i:ℚ)) := by
  obtain ⟨z,hz,hp,ht⟩ := fixed_x_bounded_signs x y C hC hx hy
  exact ⟨z,hz,geometric_ideal_preserved parent before
    (fun i => (x i:ℚ)) y (fun i => (z i:ℚ)) hp ht h⟩

-- Explicit width interval yields C=max(1,W-1) without charging repeated rows.
theorem width_interval_bounded_ideal {n : ℕ}
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (W : ℤ) (x : Fin n → ℤ) (y : Fin n → ℚ)
    (hW : 1≤W) (hx : ∀ i,0≤x i ∧ x i<W) (hy : ∀ i,0≤y i)
    (h : GeometricIdeal parent before (fun i => (x i:ℚ)) y) :
    ∃ z : Fin n → ℤ,
      (∀ i,0≤z i ∧ z i≤(n.factorial:ℤ)*max 1 (W-1)^(n-1)) ∧
      GeometricIdeal parent before (fun i => (x i:ℚ)) (fun i => (z i:ℚ)) := by
  apply bounded_ideal_geometry parent before x y (max 1 (W-1))
    (le_max_left _ _) _ hy h
  intro i j
  apply abs_le.mpr
  have hi := hx i
  have hj := hx j
  have hm : W-1≤max 1 (W-1) := le_max_right _ _
  omega


-- Remove the height normalization premise: a common rational vertical
-- translation leaves all pair differences and oriented areas unchanged.
theorem width_interval_rational_to_integer {n : ℕ}
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (W : ℤ) (x : Fin n → ℤ) (y : Fin n → ℚ)
    (hW : 1≤W) (hx : ∀ i,0≤x i ∧ x i<W)
    (h : GeometricIdeal parent before (fun i => (x i:ℚ)) y) :
    ∃ z : Fin n → ℤ,
      (∀ i,0≤z i ∧ z i≤(n.factorial:ℤ)*max 1 (W-1)^(n-1)) ∧
      GeometricIdeal parent before (fun i => (x i:ℚ)) (fun i => (z i:ℚ)) := by
  classical
  let B : ℚ := ∑ i, |y i|
  let v : Fin n → ℚ := fun i => y i+B
  have hv (i : Fin n) : 0≤v i := by
    have hm : |y i|≤B := Finset.single_le_sum
      (fun j (_ : j ∈ (univ : Finset (Fin n))) => abs_nonneg (y j)) (mem_univ i)
    have hh : -(y i)≤|y i| := neg_le_abs _
    change 0≤y i+B
    linarith
  have hp (i j : Fin n) : SignEq (y j-y i) (v j-v i) := by
    have he : v j-v i=y j-y i := by simp [v] <;> ring
    rw [he]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  have ht (i j k : Fin n) :
      SignEq (orient ((x i:ℚ),y i) ((x j:ℚ),y j) ((x k:ℚ),y k))
        (orient ((x i:ℚ),v i) ((x j:ℚ),v j) ((x k:ℚ),v k)) := by
    have he : orient ((x i:ℚ),v i) ((x j:ℚ),v j) ((x k:ℚ),v k) =
        orient ((x i:ℚ),y i) ((x j:ℚ),y j) ((x k:ℚ),y k) := by
      simp [orient,v] <;> ring
    rw [he]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩
  have h' := geometric_ideal_preserved parent before (fun i => (x i:ℚ)) y v hp ht h
  exact width_interval_bounded_ideal parent before W x v hW hx hv h'

end OPL168
