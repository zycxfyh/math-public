import HLOrbitLimitOnto
import HLOrbitSheets

open HLHalf.Round HLHalf.TupleLimit HLHalf.Sheets
open HLHalf.LimitOnto
namespace HLHalf.OntoSheetsAudit

-- An ordinary one-dimensional orbit is nontrivial.
theorem unit_orbit_distance :
    signedL1 (0 : Vec 1) (fun _ => 1) = 1 := by
  norm_num [signedL1,l1,Fin.sum_univ_one]

-- Dropping a positive lower constant permits collapsing distinct orbits.
theorem no_positive_lower_zero_map (a : ℝ) (ha : 0 < a) :
    ¬ (∀ x y : Vec 1, a*signedL1 x y ≤ l1 (0 : Vec 1) 0) := by
  intro h
  have hh := h 0 (fun _ => 1)
  rw [unit_orbit_distance,(l1_eq_zero_iff _ _).mpr rfl,mul_one] at hh
  exact (not_lt_of_ge hh) ha

-- A limit with all coordinates nonnegative can still fail to hit 1.
theorem zero_map_not_onto :
    ¬ (∀ y : Vec 1, (∀ i, 0 ≤ y i) → ∃ x : Vec 1, (fun _ : Vec 1 => (0 : Vec 1)) x = y) := by
  intro h
  obtain ⟨x,hx⟩ := h (fun _ => 1) (fun _ => by norm_num)
  have h01 := congrFun hx (0 : Fin 1)
  norm_num at h01

-- The radius assumption gives actual uniqueness on the chosen sheet.
theorem local_example :
    signedL1 (fun _ : Fin 1 => (4:ℝ)) (fun _ : Fin 1 => 4) = 0 := by
  exact (signedL1_eq_zero_iff _ _).mpr (Or.inl rfl)

#print axioms common_limit_hits_target
#print axioms common_rounded_limit_onto
#print axioms nonzero_separation
#print axioms same_sheet_l1
#print axioms sheets_disjoint
#print axioms map_eq_iff_orbit
#print axioms map_neg
#print axioms same_sheet_bounds
#print axioms nearby_unique_sheet
#print axioms unit_orbit_distance
#print axioms no_positive_lower_zero_map
#print axioms zero_map_not_onto
#print axioms local_example
end HLHalf.OntoSheetsAudit
