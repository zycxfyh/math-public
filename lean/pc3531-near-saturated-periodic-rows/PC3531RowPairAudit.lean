import PC3531RowPair
open PC3531
-- L=8 is a legal horizontal length for winding six.
example : defectRow 0 8 0=0 := by decide
example : pairDiff 0 1 1 (1:Color)=0 := by decide
example : ∀ j : Fin 8, pairDiff 0 1 j.val (-1:Color)≠0 := by decide
#print axioms exactly_one_negative
#print axioms defectRow_step
#print axioms defectRow_wrap_iff
#print axioms defectRow_reconstruction
#print axioms row_diff_eq
#print axioms pair_compatible
#print axioms proper_rows_iff
