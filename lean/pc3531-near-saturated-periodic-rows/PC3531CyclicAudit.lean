import PC3531CyclicVertical
open PC3531
open scoped BigOperators

def constantData : RowData 8 6 := (fun _ => 0, fun _ => true)
theorem constantData_ok : rowDataOK 6 constantData := by unfold rowDataOK; decide
example : liftedTable 6 (makeTable constantData 0) :=
  makeTable_valid (by decide) (by decide) _ constantData_ok 0
example : baseColors (fun y : Fin 6 => stepInt (constantData.2 y)) 0 (nextRow (5 : Fin 6)) = 0 := by decide
example : (∑ y : Fin 6, verticalInt constantData y (7 : Fin 8))=6 := by decide
#print axioms prefix_succ
#print axioms base_next
#print axioms base_unique
#print axioms makeTable_valid
#print axioms liftedTable_has_data
#print axioms makeTable_params_unique
#print axioms cyclicTableEquiv
#print axioms cyclic_table_count
#print axioms nextRow_bijective
#print axioms verticalInt_unit
#print axioms verticalInt_sum
#print axioms verticalInt_cast
#print axioms lifted_all_column_winding
