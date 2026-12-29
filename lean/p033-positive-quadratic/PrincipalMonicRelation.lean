import PrincipalPolynomialBridge
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
namespace PositiveQuadratic
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace System
variable (F : System (ι := ι) ℚ≥0)

/-- An exact polynomial identity for bounded-degree principal-power sequences:
    a nonzero finite linear combination of actual weight-one principal
    powers vanishes for every initial weight-one vector. Since the
    coefficient field is Q, the largest nonzero coefficient may be
    normalized to one, giving the train identity. -/
theorem principal_relation_of_bounded
    (h : ∃ B : ℕ, ∀ k i, (F.principalRational k i).totalDegree ≤ B) :
    ∃ (s : Finset ℕ) (c : ℕ → ℚ), (∃ k ∈ s, c k ≠ 0) ∧
      ∀ u : ι → ℚ, ∑ k ∈ s, c k • F.principal u k = 0 := by
  classical
  obtain ⟨B,hB⟩ := h
  let T := MvPolynomial.restrictTotalDegree ι ℚ B
  let V := ℚ × (ι → T)
  let v (k : ℕ) : V := (1, fun i =>
    ⟨F.principalRational k i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hB k i)⟩)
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
  have hv (k : ℕ) : L (v k) = F.principal u k := by
    rw [F.principal_eq_rational]
    rfl
  have hz := congrArg L hs
  simp only [map_sum,map_smul,map_zero,hv] at hz
  exact hz

theorem principal_relation_of_noQuadraticCycle (h : F.S.noQuadraticCycle) :
    ∃ (s : Finset ℕ) (c : ℕ → ℚ), (∃ k ∈ s, c k ≠ 0) ∧
      ∀ u : ι → ℚ, ∑ k ∈ s, c k • F.principal u k = 0 :=
  by
  obtain ⟨M,hM⟩ := F.S.principal_bounded_iff_noQuadraticCycle.mpr h
  exact F.principal_relation_of_bounded ⟨M,fun k i => (F.principalRational_degree k i).symm ▸ hM k i⟩
theorem principal_monic_identity_of_bounded
    (h : ∃ B : ℕ, ∀ k i, (F.principalRational k i).totalDegree ≤ B) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ → ℚ,
      ∀ u : ι → ℚ,
        F.principal u m + ∑ k ∈ Finset.range m, c k • F.principal u k = 0 := by
  classical
  obtain ⟨s,b,⟨j,hj,hbj⟩,hb⟩ := F.principal_relation_of_bounded h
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
  have hsum (u : ι → ℚ) : ∑ k ∈ t, b k • F.principal u k = 0 := by
    rw [Finset.sum_filter]
    convert hb u using 1
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hbk : b k = 0 <;> simp [hbk]
  have hnormalized (u : ι → ℚ) :
      F.principal u m + ∑ k ∈ Finset.range m, c k • F.principal u k = 0 := by
    have hcT : ∑ k ∈ t, c k • F.principal u k = 0 := by
      calc
        _ = (b m)⁻¹ • (∑ k ∈ t, b k • F.principal u k) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [c,if_pos hk,mul_smul]
        _ = _ := by rw [hsum u,smul_zero]
    have hcRange : ∑ k ∈ Finset.range (m+1), c k • F.principal u k = 0 := by
      rw [← Finset.sum_subset hsub (by intro k hk hkt; simp [c,hkt])]
      exact hcT
    rw [Finset.sum_range_succ,hcm,one_smul,add_comm] at hcRange
    exact hcRange
  have hmpos : 0 < m := by
    by_contra! hn
    have hz : m = 0 := by omega
    have hh := hnormalized (0 : ι → ℚ)
    rw [hz] at hh
    simp [principal] at hh
  exact ⟨m,hmpos,c,hnormalized⟩

theorem principal_monic_identity_of_noQuadraticCycle (h : F.S.noQuadraticCycle) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : ℕ → ℚ,
      ∀ u : ι → ℚ,
        F.principal u m + ∑ k ∈ Finset.range m, c k • F.principal u k = 0 :=
  by
  obtain ⟨M,hM⟩ := F.S.principal_bounded_iff_noQuadraticCycle.mpr h
  exact F.principal_monic_identity_of_bounded ⟨M,fun k i => (F.principalRational_degree k i).symm ▸ hM k i⟩

theorem principal_monic_iff_noQuadraticCycle :
    (∃ m : ℕ,0<m ∧ ∃ c : ℕ → ℚ,F.PrincipalMonicGeneral m c) ↔
      F.S.noQuadraticCycle := by
  constructor
  · rintro ⟨m,hm,c,h⟩
    exact F.monic_train_iff_noQuadraticCycle.mp
      (F.principal_implies_plenary_normalized m hm c h)
  · intro h
    obtain ⟨m,hm,c,hc⟩ := F.principal_monic_identity_of_noQuadraticCycle h
    exact ⟨m,hm,c,hc⟩

theorem normalized_principal_iff_plenary :
    (∃ m : ℕ,0<m ∧ ∃ c : ℕ → ℚ,F.PrincipalMonicGeneral m c) ↔
      (∃ m : ℕ,0<m ∧ ∃ c : ℕ → ℚ,F.PlenaryMonic m c) :=
  F.principal_monic_iff_noQuadraticCycle.trans F.monic_train_iff_noQuadraticCycle.symm

#print axioms principal_relation_of_bounded
#print axioms principal_monic_iff_noQuadraticCycle
#print axioms normalized_principal_iff_plenary
end System
end PositiveQuadratic
