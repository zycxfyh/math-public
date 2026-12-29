import ProfilePowerCentral
import ProfilePowerOuter

namespace SparsePartition.RealPower
noncomputable section

lemma power_balanced_zero {p : ℝ} (hp : 1 ≤ p) (m : ℕ) : threeBalanced p m 0 = 0 := by
  simp [threeBalanced,zero_cost hp]

lemma power_end_single {p : ℝ} {m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m) :
    F m p m ≤ threeBalanced p m m := by
  have h := power_balanced_mono hp hm (Nat.zero_le m) le_rfl
  rw [power_balanced_zero hp] at h
  have h0 : F m p m = 0 := by
    unfold F g
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  rwa [h0]

/-- The split into a pure part and an even residual agrees with the
    single-quota cost at the common endpoint a=m. -/
lemma power_outer_closed {p : ℝ} {m a : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) (ha : a ≤ m) :
    minimumValue p 3 m a = some (threeOuterScore p m a) := by
  rcases eq_or_lt_of_le ha with he|h
  · subst a
    have hp1 : 1 ≤ p := by linarith
    have h := power_central_exact (b:=0) hp hm (by omega)
    have h0 : F m p m = 0 := by
      unfold F g
      simp [Real.zero_rpow (show p ≠ 0 by linarith)]
    rw [threeOuterScore,min_eq_right (power_end_single hp1 hm),h0]
    simpa [twoPower,zero_cost hp1] using h
  exact power_outer_exact hp hm h

lemma power_flip {p c : ℝ} {m a : ℕ} (ha : a ≤ 3*m)
    (h : minimumValue p 3 m (3*m-a) = some c) :
    minimumValue p 3 m a = some c := by
  have ho : 3*m-a ≤ 3*m := by omega
  have hf (v : ℝ) : v ∈ values p 3 m (3*m-a) ↔ v ∈ values p 3 m a := by
    rw [values_iff,values_iff]
    unfold candidate
    rw [show 3*m-(3*m-a)=a by omega,or_comm]
  simp only [minimumValue,ite_eq_left ha,ite_eq_left ho,List.min?_eq_some_iff] at h ⊢
  exact ⟨(hf c).mp h.1,fun v hv => h.2 v ((hf v).mpr hv)⟩

/-- Powered minimum for the smaller shore b. -/
def powerProfile (p : ℝ) (m b : ℕ) : ℝ :=
  if b ≤ m then threeOuterScore p m b else twoPower p m (b-m)

lemma power_smaller {p : ℝ} {m b : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m) (hb : 2*b ≤ 3*m) :
    minimumValue p 3 m b = some (powerProfile p m b) := by
  unfold powerProfile
  by_cases h : b ≤ m
  · rw [ite_eq_left h]
    exact power_outer_closed hp hm h
  rw [ite_eq_right h]
  have he := power_central_exact (b:=b-m) hp hm (by omega)
  rwa [show m+(b-m) = b by omega] at he

/-- All shore sizes including the empty shore, both central endpoints,
    and both orders of the two shores. -/
theorem power_minimum_formula {p : ℝ} {m a : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (ha : a ≤ 3*m) :
    minimumValue p 3 m a = some (powerProfile p m (min a (3*m-a))) := by
  rcases le_total a (3*m-a) with h|h
  · rw [min_eq_left h]
    exact power_smaller hp hm (by omega)
  · rw [min_eq_right h]
    exact power_flip ha (power_smaller hp hm (by omega))

#print axioms power_outer_closed
#print axioms power_minimum_formula
end
end SparsePartition.RealPower
