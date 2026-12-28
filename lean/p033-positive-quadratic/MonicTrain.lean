import PlenaryRelation
namespace PositiveQuadratic
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace System
variable (F : System (ι := ι) ℚ≥0)

/-- Actual monic train identity in the paper's indexing: zero-based
    plenary m corresponds to x^[m+1]. Its coefficients are independent
    of the initial weight-one vector u, and m≥1. -/
theorem monic_train_identity_of_bounded
    (h : ∃ B : ℕ, ∀ k i, (F.rational.coordinates k i).totalDegree ≤ B) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ → ℚ,
      ∀ u : ι → ℚ,
        F.plenary u m + ∑ k ∈ Finset.range m, c k • F.plenary u k = 0 := by
  classical
  obtain ⟨s,b,⟨j,hj,hbj⟩,hb⟩ := F.plenary_relation_of_bounded h
  let t := s.filter (fun k => b k ≠ 0)
  have ht : t.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hbj⟩⟩
  let m : ℕ := t.max' ht
  have hm : m ∈ t := Finset.max'_mem t ht
  have hbm : b m ≠ 0 := (Finset.mem_filter.mp hm).2
  have hsub : t ⊆ Finset.range (m+1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' t k hk))
  let c (k : ℕ) : ℚ := if k ∈ t then (b m)⁻¹ * b k else 0
  have hcm : c m = 1 := by simp [c,hm,hbm]
  have hsum (u : ι → ℚ) : ∑ k ∈ t, b k • F.plenary u k = 0 := by
    rw [Finset.sum_filter]
    convert hb u using 1
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hbk : b k = 0 <;> simp [hbk]
  have hnormalized (u : ι → ℚ) :
      F.plenary u m + ∑ k ∈ Finset.range m, c k • F.plenary u k = 0 := by
    have hcT : ∑ k ∈ t, c k • F.plenary u k = 0 := by
      calc
        _ = (b m)⁻¹ • (∑ k ∈ t, b k • F.plenary u k) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [c,if_pos hk,mul_smul]
        _ = _ := by rw [hsum u,smul_zero]
    have hcRange : ∑ k ∈ Finset.range (m+1), c k • F.plenary u k = 0 := by
      rw [← Finset.sum_subset hsub (by intro k hk hkt; simp [c,hkt])]
      exact hcT
    rw [Finset.sum_range_succ,hcm,one_smul,add_comm] at hcRange
    exact hcRange
  have hmpos : 0 < m := by
    by_contra! hn
    have hz : m = 0 := by omega
    have hh := hnormalized (0 : ι → ℚ)
    rw [hz] at hh
    simp [plenary] at hh
  exact ⟨m,hmpos,c,hnormalized⟩

theorem monic_train_identity_of_noQuadraticCycle (h : F.S.noQuadraticCycle) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ → ℚ,
      ∀ u : ι → ℚ,
        F.plenary u m + ∑ k ∈ Finset.range m, c k • F.plenary u k = 0 :=
  F.monic_train_identity_of_bounded (F.rational_bounded_iff_noQuadraticCycle.mpr h)
#print axioms monic_train_identity_of_bounded
#print axioms monic_train_identity_of_noQuadraticCycle
end System
end PositiveQuadratic

