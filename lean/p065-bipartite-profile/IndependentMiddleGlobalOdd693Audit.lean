import ProfileMiddleGlobalOdd693Native
namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

theorem tighter_odd693_even_positive {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 60=some c ∧ minimumValue p 3 60 90=some c := by
  obtain ⟨c,h,hmax,_⟩ := inter_global_center_60_693 (m:=60)
    (by norm_num [interGate693]) hp hp3
  exact ⟨c,hmax,by simpa using h⟩

theorem tighter_odd693_odd_positive {p : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 693=some c ∧ minimumValue p 3 693 1039=some c ∧
      minimumValue p 3 693 1040=some c := by
  obtain ⟨c,h,hmax,H⟩ := inter_global_center_60_693 (m:=693)
    (by norm_num [interGate693]) hp hp3
  exact ⟨c,hmax,by simpa using h,(H 1040 (by omega)).mpr (Or.inr (by norm_num))⟩

theorem tighter_odd693_outer_negative {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 60=some c) : minimumValue p 3 60 31≠some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center_60_693 (m:=60) (by norm_num [interGate693]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro H'
  have HH := (H 31 (by omega)).mp H'
  omega

theorem tighter_odd693_inner_negative {p c : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hc : maximumValue p 3 693=some c) : minimumValue p 3 693 1038≠some c := by
  obtain ⟨d,_,hd,H⟩ := inter_global_center_60_693 (m:=693) (by norm_num [interGate693]) hp hp3
  have he := Option.some.inj (hd.symm.trans hc)
  subst d
  intro H'
  have HH := (H 1038 (by omega)).mp H'
  omega

-- Negative guards are not claimed to be counterexamples below the threshold.
theorem tighter_odd693_even_guard_negative : ¬ interGate693 58 := by norm_num [interGate693]
theorem tighter_odd693_odd_guard_negative : ¬ interGate693 691 := by norm_num [interGate693]

#print axioms interD_55_16
#print axioms interD_lipschitz_55_16
#print axioms inter_pair_gap_693
#print axioms inter_error_693_of
#print axioms inter_global_center_guarded_693
#print axioms inter_global_extremizer_guarded_693
#print axioms inter_gate693_error
#print axioms inter_global_center_60_693
#print axioms inter_global_extremizer_60_693
#print axioms tighter_odd693_even_positive
#print axioms tighter_odd693_odd_positive
#print axioms tighter_odd693_outer_negative
#print axioms tighter_odd693_inner_negative
#print axioms tighter_odd693_even_guard_negative
#print axioms tighter_odd693_odd_guard_negative
#check inter_global_extremizer_60_693
end
end SparsePartition.RealPower
