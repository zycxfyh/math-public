import PC3531DoubleNearCount
open PC3531
def weakExample : WeakRow 2 1 := ⟨fun _ => 0, by intro _ _ _; exact le_rfl⟩
example : rowDataOK 0 (doubleData (0:Fin 2) weakExample) := by unfold rowDataOK; decide
example : cyclicTableCount 2 2 0=18 := by
  have h := doubleNear_table_closed_count 2 1 (by decide) (by decide)
  simpa using h
#print axioms cutEquiv
#print axioms cut_next
#print axioms cut_data_antitone
#print axioms doubleDataEquiv
#print axioms weakSubsetEquiv
#print axioms doubleNear_table_closed_count
