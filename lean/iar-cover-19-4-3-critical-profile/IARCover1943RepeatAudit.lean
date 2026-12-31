import IARCover1943RepeatMass
import IARCover1943NoDuplicate
import IARCover1943Matchings

open IARCover1943
open scoped BigOperators

#print axioms IARCover1943.triple_restore
#print axioms IARCover1943.excess_row
#print axioms IARCover1943.all_excess_binary
#print axioms IARCover1943.triple_multiplicity_le_two
#print axioms IARCover1943.total_excess_ordered
#print axioms IARCover1943.sorted_partition
#print axioms IARCover1943.ordered_six_sorted
#print axioms IARCover1943.exact_repeat_count
#print axioms IARCover1943.no_duplicate_blocks
#print axioms IARCover1943.exceptional_card
#print axioms IARCover1943.gap_card
#print axioms IARCover1943.matching_at_a
#print axioms IARCover1943.matching_symm
#print axioms IARCover1943.matching_disjoint
#print axioms IARCover1943.critical_matchings

example : (257 * 4 - 969 : Nat) = 59 := by decide
example : (17 - 7 : Nat) = 10 := by decide
example : (6 * 59 : Nat) = 354 := by decide
