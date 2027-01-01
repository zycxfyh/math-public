import OPL295StripCard

open OPL295
namespace OPL295CardAudit

#print axioms invWord_length
#print axioms invWordCoordinates_injective
#print axioms invWord_finite
#print axioms fixed_inversion_strip_card_le
#print axioms avoidingCount_zero

example : avoidingCount 0 0=1 := avoidingCount_zero

theorem actual_strip_count : avoidingCount 5 10 ≤ avoidingCount 6 10 :=
  fixed_inversion_strip_card_le 5 10 4 (by decide) (by decide)
    (by decide) (by decide) (by decide)

#print axioms actual_strip_count

end OPL295CardAudit
