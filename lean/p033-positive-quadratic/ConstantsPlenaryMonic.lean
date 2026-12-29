import ConstantsHomogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
namespace PositiveQuadratic.ConstantsCandidate
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace RawSystem
variable (F : RawSystem (ι := ι))

/-- An exact polynomial identity for bounded-degree principal-power sequences:
    a nonzero finite linear combination of actual weight-one principal
    powers vanishes for every initial weight-one vector. Since the
    coefficient field is Q, the largest nonzero coefficient may be
    normalized to one, giving the train identity. -/
theorem plenary_relation_of_bounded
    (h : ∃ B : ℕ, ∀ k i, (F.plenaryRational k i).totalDegree ≤ B) :
    ∃ (s : Finset ℕ) (c : ℕ → ℚ), (∃ k ∈ s, c k ≠ 0) ∧
      ∀ u : ι → ℚ, ∑ k ∈ s, c k • F.plenary u k = 0 := by
  classical
  obtain ⟨B,hB⟩ := h
  let T := MvPolynomial.restrictTotalDegree ι ℚ B
  let V := ℚ × (ι → T)
  let v (k : ℕ) : V := (1, fun i =>
    ⟨F.plenaryRational k i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hB k i)⟩)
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
  have hv (k : ℕ) : L (v k) = F.plenary u k := by
    rw [F.plenary_eq_rational]
    rfl
  have hz := congrArg L hs
  simp only [map_sum,map_smul,map_zero,hv] at hz
  exact hz

theorem plenary_monic_identity_of_bounded
    (h : ∃ B : ℕ, ∀ k i, (F.plenaryRational k i).totalDegree ≤ B) :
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

theorem plenary_shift (u : ι → ℚ) (a k : ℕ) :
    F.plenary u (a+k) = F.plenary (F.plenary u a).2 k := by
  induction k with
  | zero =>
    rw [Nat.add_zero]
    change F.plenary u a = (1,(F.plenary u a).2)
    rw [F.plenary_eq_rational]
  | succ k ih =>
    rw [Nat.add_succ]; change F.baricMul (F.plenary u (a+k)) (F.plenary u (a+k)) = F.baricMul (F.plenary (F.plenary u a).2 k) (F.plenary (F.plenary u a).2 k); rw [ih]

def PlenaryMonic (m : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ u : ι → ℚ, F.plenary u m + ∑ k ∈ Finset.range m, c k • F.plenary u k = 0

theorem polynomial_relation_shift (m : ℕ) (c : ℕ → ℚ)
    (h : F.PlenaryMonic m c) (a : ℕ) (i : ι) :
    F.plenaryRational (a+m) i +
      ∑ k ∈ Finset.range m, c k • F.plenaryRational (a+k) i = 0 := by
  apply MvPolynomial.funext
  intro u
  let L : BaricSpace ι →ₗ[ℚ] ℚ :=
    { toFun := fun z => z.2 i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hv (k : ℕ) : L (F.plenary u k) = eval u (F.plenaryRational k i) := by
    rw [F.plenary_eq_rational]; rfl
  have hs : F.plenary u (a+m) + ∑ k ∈ Finset.range m, c k • F.plenary u (a+k) = 0 := by
    simp only [F.plenary_shift]
    exact h _
  have hh := congrArg L hs
  simp only [map_add,map_sum,map_smul,map_zero,hv] at hh
  simpa [Algebra.smul_def] using hh

theorem bounded_of_plenary_monic (m : ℕ) (hm : 0 < m) (c : ℕ → ℚ)
    (h : F.PlenaryMonic m c) :
    ∃ B : ℕ, ∀ k i, (F.plenaryRational k i).totalDegree ≤ B := by
  classical
  let B := (Finset.range m).sup (fun k => Finset.univ.sup (fun i : ι => (F.plenaryRational k i).totalDegree))
  let T := MvPolynomial.restrictTotalDegree ι ℚ B
  have hb : ∀ k < m, ∀ i : ι, (F.plenaryRational k i).totalDegree ≤ B := by
    intro k hk i
    exact (Finset.le_sup (f := fun i : ι => (F.plenaryRational k i).totalDegree) (Finset.mem_univ i)).trans (Finset.le_sup (f := fun k => Finset.univ.sup (fun i : ι => (F.plenaryRational k i).totalDegree)) (Finset.mem_range.mpr hk))
  refine ⟨B,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k<m
    · exact hb k hk
    · intro i
      let a := k-m
      have he : a+m=k := Nat.sub_add_cancel (by omega)
      have hrel := F.polynomial_relation_shift m c h a i
      rw [he] at hrel
      have hcoord : F.plenaryRational k i =
          -(∑ j ∈ Finset.range m, c j • F.plenaryRational (a+j) i) :=
        eq_neg_of_add_eq_zero_left hrel
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      change F.plenaryRational k i ∈ T
      rw [hcoord]
      apply T.neg_mem
      apply T.sum_mem
      intro j hj
      apply T.smul_mem
      apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      exact ih (a+j) (by have := Finset.mem_range.mp hj; omega) i

theorem plenary_monic_iff_bounded :
    (∃ m:ℕ,0<m ∧ ∃ c:ℕ→ℚ,F.PlenaryMonic m c) ↔
      ∃ B,∀ k i,(F.plenaryRational k i).totalDegree≤B := by
  constructor
  · rintro ⟨m,hm,c,h⟩
    exact F.bounded_of_plenary_monic m hm c h
  · exact F.plenary_monic_identity_of_bounded

theorem plenary_monic_iff_live_noQuadraticCycle
    (S D : Finset ι) (T:ℕ) (hDS:D⊆S) (hfix:F.S.nextActive S D=D)
    (h : ∀ k,T≤k→F.S.live k=S ∧ F.S.active k=D) :
    (∃ m:ℕ,0<m ∧ ∃ c:ℕ→ℚ,F.PlenaryMonic m c) ↔
      (F.S.liveSupport S D hDS hfix).noQuadraticCycle := by
  rw [F.plenary_monic_iff_bounded]
  simp only [F.plenaryRational_degree]
  exact F.stable_bounded_iff S D T hDS hfix h

#print axioms plenary_monic_iff_bounded
#print axioms plenary_monic_iff_live_noQuadraticCycle
end RawSystem
end PositiveQuadratic.ConstantsCandidate
