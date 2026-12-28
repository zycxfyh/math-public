import UlamOrbitCount
namespace UlamFive
set_option maxRecDepth 10000

theorem original_all_orbit_sizes :
    (orbitSet 0).card = 20 ∧ (orbitSet 1).card = 120 ∧
    (orbitSet 2).card = 20 ∧ (orbitSet 3).card = 20 :=
  ⟨original_orbit_sizes 0, original_orbit_sizes 1, original_orbit_sizes 2, original_orbit_sizes 3⟩

theorem control_different_representatives :
    ¬ RelabelEq (representative 0) (representative 3) := by
  intro h
  have h' := representatives_inequivalent 0 3 h
  contradiction

theorem control_class_wrong_cover :
    ck augAdj augCovers [none,some 0] [] (.cyl 37) = false := by decide

#check original_catalogue_complete
#check native_row_valid
#check original_four_exact_orbits
#check original_global_extremizer_count
#check original_all_orbit_sizes
#print axioms aug_cover_members
#print axioms spread_cover
#print axioms root_classified
#print axioms indexed_classify
#print axioms original_catalogue_complete
#print axioms native_row_valid
#print axioms radius_bound
#print axioms distinct_row_count
#print axioms row_orbit
#print axioms scores_distinct
#print axioms score_invariant
#print axioms representatives_inequivalent
#print axioms representatives_valid
#print axioms original_four_exact_orbits
#print axioms native_rows_inj
#print axioms identity_catalogue
#print axioms containing_id_card
#print axioms containing_card
#print axioms incidence_eq
#print axioms original_global_extremizer_count
#print axioms norm_count_checked
#print axioms orbit_incidence_eq
#print axioms original_orbit_sizes
#print axioms original_all_orbit_sizes
#print axioms control_different_representatives
#print axioms control_class_wrong_cover
end UlamFive

