import PC3531AxisSaturation

namespace PC3531
open scoped BigOperators

-- Small even axis six permits either saturated sign; size four does not.
theorem period_six_compatible : (6:Color)*(1:Color)=0 := by decide
theorem period_four_incompatible : (4:Color)*(1:Color)≠0 := by decide

#print axioms sum_saturates_one
#print axioms signed_sum_saturation
#print axioms saturated_axis_increment
#print axioms axis_linear
#print axioms axisSectorEquiv
#print axioms saturated_sector_period_necessary
#print axioms saturated_period_dvd_three
#print axioms saturated_even_period_dvd_six
#print axioms period_six_compatible
#print axioms period_four_incompatible
end PC3531
