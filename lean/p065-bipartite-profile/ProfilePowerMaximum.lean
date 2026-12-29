import ProfilePowerMinimum

/-!
A crossing certificate consists of an index and two comparisons.
It only involves the rounded-three and single-quota profiles. In
particular, the theorem needs no decision procedure for real powers.
-/
namespace SparsePartition.RealPower
noncomputable section

def PowerCross (p : ℝ) (m j : ℕ) : Prop :=
  m/2 ≤ j ∧ j < m ∧ threeBalanced p m j ≤ F m p j ∧
    F m p (j+1:ℕ) ≤ threeBalanced p m (j+1)

def powerPeak (p : ℝ) (m j : ℕ) : ℝ :=
  max (threeCenterCap p m) (max (threeBalanced p m j) (F m p (j+1:ℕ)))

/-- Above the midpoint a true comparison persists to the left. -/
lemma power_compare_mono {p : ℝ} {m i j : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m)
    (hi : m/2 ≤ i) (hij : i ≤ j) (hj : j ≤ m)
    (ht : threeBalanced p m j ≤ F m p j) :
    threeBalanced p m i ≤ F m p i :=
  (power_balanced_mono hp hm hij hj).trans (ht.trans (single_high_anti hp hi hij hj))

theorem power_cross_exists {p : ℝ} {m : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) :
    ∃ j, PowerCross p m j := by
  classical
  let S := (Finset.Ico (m/2) m).filter (fun j => threeBalanced p m j ≤ F m p j)
  have h0 : m/2 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,?_⟩
    have h := small_triple_lower (a:=m/2) (x:=0) (y:=0) (z:=m/2)
      hp (show 0 < m by omega) (by omega) (by omega) (by omega) (by omega)
    simpa [zero_cost (show 1 ≤ p by linarith)] using h
  let j := S.max' ⟨_,h0⟩
  have hj := Finset.mem_filter.mp (Finset.max'_mem S ⟨_,h0⟩)
  have hi : m/2 ≤ j ∧ j < m := Finset.mem_Ico.mp hj.1
  refine ⟨j,hi.1,hi.2,hj.2,?_⟩
  by_cases he : j+1 = m
  · rw [he]
    exact power_end_single (by linarith) hm
  by_contra! hbad
  have hn : j+1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hbad.le⟩
  have hb : j+1 ≤ j := Finset.le_max' S _ hn
  omega

lemma power_profile_upper {p : ℝ} {m j b : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (hj : PowerCross p m j) (hb : 2*b ≤ 3*m) :
    powerProfile p m b ≤ powerPeak p m j := by
  obtain ⟨h₀,h₁,_,_⟩ := hj
  have hp1 : 1 ≤ p := by linarith
  unfold powerProfile powerPeak
  by_cases h : b ≤ m
  · rw [ite_eq_left h,threeOuterScore]
    refine le_trans ?_ (le_max_right _ _)
    by_cases h' : b ≤ j
    · exact (min_le_left _ _).trans
        ((power_balanced_mono hp1 hm h' h₁.le).trans (le_max_left _ _))
    exact (min_le_right _ _).trans
      ((single_high_anti hp1 (a:=j+1) (by omega) (by omega) h).trans (le_max_right _ _))
  rw [ite_eq_right h]
  refine le_trans ?_ (le_max_left _ _)
  unfold twoPower threeCenterCap
  exact add_le_add (power_low_mono hp1 (by omega) (by omega))
    (power_low_mono hp1 (by omega) (by omega))

/-- One of three explicit shores attains the powered maximum, ties allowed. -/
theorem power_peak_witness {p : ℝ} {m j : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (hj : PowerCross p m j) :
    ∃ a, (a = m+m/2 ∨ a = j ∨ a = j+1) ∧ 2*a ≤ 3*m ∧
      minimumValue p 3 m a = some (powerPeak p m j) := by
  obtain ⟨_,h₁,ht,hn⟩ := hj
  unfold powerPeak
  rcases le_total (max (threeBalanced p m j) (F m p (j+1:ℕ))) (threeCenterCap p m) with h|h
  · rw [max_eq_left h]
    exact ⟨_,Or.inl rfl,by omega,power_center_exact hp hm⟩
  rw [max_eq_right h]
  rcases le_total (F m p (j+1:ℕ)) (threeBalanced p m j) with h'|h'
  · rw [max_eq_left h']
    refine ⟨j,Or.inr (Or.inl rfl),by omega,?_⟩
    rw [power_outer_exact hp hm h₁,threeOuterScore,min_eq_left ht]
  · rw [max_eq_right h']
    refine ⟨j+1,Or.inr (Or.inr rfl),by omega,?_⟩
    rw [power_outer_closed hp hm (show j+1 ≤ m by omega),threeOuterScore,min_eq_right hn]

/-- The original graph maximum for every real p ≥ 3 and every m ≥ 2. -/
theorem power_maximum_formula {p : ℝ} {m j : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (hj : PowerCross p m j) :
    maximumValue p 3 m = some (powerPeak p m j) := by
  obtain ⟨a,_,ha,he⟩ := power_peak_witness hp hm hj
  apply List.max?_eq_some_iff.mpr
  refine ⟨List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),he⟩,?_⟩
  intro d hd
  obtain ⟨b,hb,h⟩ := List.mem_filterMap.mp hd
  have hb' : b ≤ 3*m := by have := List.mem_range.mp hb; omega
  have eq := Option.some.inj (h.symm.trans (power_minimum_formula hp hm hb'))
  rw [eq]
  exact power_profile_upper hp hm hj (by omega)

theorem three_power_exact {p : ℝ} {m : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) :
    ∃ j, PowerCross p m j ∧ maximumValue p 3 m = some (powerPeak p m j) := by
  obtain ⟨j,hj⟩ := power_cross_exists hp hm
  exact ⟨j,hj,power_maximum_formula hp hm hj⟩

#print axioms power_compare_mono
#print axioms power_cross_exists
#print axioms power_peak_witness
#print axioms power_maximum_formula
#print axioms three_power_exact
end
end SparsePartition.RealPower
