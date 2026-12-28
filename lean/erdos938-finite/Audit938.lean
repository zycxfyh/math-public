import Count938Data.Result
open Erdos938Finite Erdos938Finite.CountData
#check finiteResult
#check originalFiniteResult
#check official_iff
#check official_nth_next
#check Erdos938Finite.Data.treeSize
#print axioms finiteResult
#print axioms originalFiniteResult
#print axioms counted_complete
#print axioms official_iff
#print axioms official_nth_next
#print axioms representation_unique
#print axioms mem_values_iff
#print axioms bFull
#print axioms aFull
-- Isolated true row and deliberately shortened/incorrect count controls.
example : rowsOK .b 1 [⟨3162277661,3162435770⟩]=true := by decide +kernel
example : rowsOK .b 1 [⟨3162277662,3162435770⟩]=false := by decide +kernel
example : countRows .b 1 [⟨3162277661,3162435770⟩]=158110 := by decide +kernel
example : countRows .b 1 [⟨3162277661,3162435770⟩]≠158109 := by decide +kernel
example : rowLength .b 4 ⟨5,8⟩=0 := by decide +kernel
example : rowLength .b 4 ⟨5,8⟩≠4 := by decide +kernel
-- A genuine AP3 that crosses the preceding state boundary must be rejected.
example : scan (.two 1728 1764) [1800]=none := by decide +kernel
