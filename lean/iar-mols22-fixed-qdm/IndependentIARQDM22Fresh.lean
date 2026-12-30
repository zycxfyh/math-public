import IARQDM22Audit

set_option autoImplicit false
namespace IARQDM22

def caseSizes : List Nat := ((List.finRange 23).drop 6).map
  (fun x => (tuples seed x (witnessRows x)).length)

-- Exact independent kernel count of the domain products (not a search log).
theorem all_case_sizes : caseSizes = [36,36,36,36,36,36,4,4,4,4,4,4,24,3,3,8,8] := by decide +kernel

theorem total_case_products : caseSizes.sum = 286 := by
  rw [all_case_sizes]
  decide +kernel

-- Fresh independent consumer of the actual original-shaped exposed terminal.
theorem no_fixed_extension : ¬ ∃ (x : Row) (g : Row → C), ValidColumn seed x g := by
  rintro ⟨x,g,h⟩
  exact fixed_seed_no_seventh_column x g h

#check fixed_seed_no_seventh_column
#print axioms hole_injective
#print axioms mem_shared
#print axioms residue_sum_zero
#print axioms pair_sum_zero
#print axioms sum_shared_add
#print axioms shifted_forced
#print axioms shifted_collision
#print axioms shifted_fits
#print axioms shifted_compatible
#print axioms mem_domain
#print axioms map_mem_tuples
#print axioms no_column_of_blocker
#print axioms seed_shape
#print axioms seed_hole_exact
#print axioms seed_zero
#print axioms seed_sum
#print axioms seed_diffs
#print axioms block6
#print axioms block7
#print axioms block8
#print axioms block9
#print axioms block10
#print axioms block11
#print axioms block12
#print axioms block13
#print axioms block14
#print axioms block15
#print axioms block16
#print axioms block17
#print axioms block18
#print axioms block19
#print axioms block20
#print axioms block21
#print axioms block22
#print axioms all_blocks
#print axioms fixed_seed_no_seventh_column
#print axioms dropped_row_survives
#print axioms hole12_original_blocks
#print axioms all_case_sizes
#print axioms total_case_products
#print axioms no_fixed_extension
end IARQDM22
