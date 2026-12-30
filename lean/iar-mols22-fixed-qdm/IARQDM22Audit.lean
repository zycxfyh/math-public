import IARQDM22Terminal

namespace IARQDM22

-- The certificate has substantive local information: dropping row 22 from
-- hole-12's three-row blocker lets an actual partial assignment survive.
theorem dropped_row_survives :
    [(20,5), (10,0)] ∈ survivors seed 12 [20,10] := by decide +kernel

theorem hole12_original_blocks :
    survivors seed 12 [20,10,22] = [] := by decide +kernel

#print axioms seed_shape
#print axioms seed_hole_exact
#print axioms seed_zero
#print axioms seed_sum
#print axioms seed_diffs
#print axioms pair_sum_zero
#print axioms shifted_forced
#print axioms no_column_of_blocker
#print axioms all_blocks
#print axioms fixed_seed_no_seventh_column
#print axioms dropped_row_survives
#print axioms hole12_original_blocks
end IARQDM22
