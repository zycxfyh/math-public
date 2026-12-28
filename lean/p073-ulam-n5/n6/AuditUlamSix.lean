import UlamSixOrbitCount
open UlamSix
#check original_nonlifted_upper
#check original_nonlifted_maximum
#check original_catalogue_complete
#check containing_id_card
#check original_four_exact_orbits
#check original_global_extremizer_count
#check original_orbit_sizes
#print axioms original_nonlifted_upper
#print axioms original_nonlifted_maximum
#print axioms original_catalogue_complete
#print axioms containing_id_card
#print axioms original_four_exact_orbits
#print axioms original_global_extremizer_count
#print axioms original_orbit_sizes
#print axioms native_row_valid

open UlamFive
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem reject_root_missing_branch : ckBound 23 adjacent coverSets [0] rootP (.branch 0 (.color []) (.color [])) = false := by decide
theorem reject_empty_coloring : ckBound 23 adjacent coverSets [0] rootP (.color []) = false := by decide
theorem reject_missing_cover : ckBound 23 adjacent coverSets [0] rootP (.cyl 57) = false := by decide
theorem reject_adjacent_same_color : ckBound 23 adjacent coverSets [] [0,1] (.color [[0,1]]) = false := by decide
#print axioms reject_root_missing_branch
#print axioms reject_empty_coloring
#print axioms reject_missing_cover
#print axioms reject_adjacent_same_color
end UlamSix