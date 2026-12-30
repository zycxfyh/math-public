-- UNCOMPILED fresh consumer; kernel concrete controls.
import P112GridRectangleBridge
open RangeParityLinear
def diag2 : Fin 2 ↪ Grid 2 := ⟨fun i => (i,i), fun _ _ h => congrArg Prod.fst h⟩
def all2 : Occupancy 2 := fun _ => 1
def whole2 : Box 2 := ⟨0,1,0,1⟩
def single2 : Box 2 := ⟨1,1,1,1⟩
example : (pointSet diag2 all2).card = 2 := by decide
example : countInBox whole2 (pointSet diag2 all2) = 2 := by decide
example : rectangleForm diag2 whole2 all2 = 0 := by decide
example : countInBox single2 (pointSet diag2 all2) = 1 := by decide
example : rectangleForm diag2 single2 all2 = 1 := by decide
#print axioms pointSet_legal
#print axioms pointSet_mem
#print axioms pointSet_injective
#print axioms count_eq_indices
#print axioms zmod2_sum_count
#print axioms rectangleForm_eq_count
#print axioms literal_grid_uniform_bound
