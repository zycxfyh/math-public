import UlamSixValidCore
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem cat_ok_0 : catOK 0 = true := by decide
theorem cat_ok_1 : catOK 1 = true := by decide
theorem cat_ok_2 : catOK 2 = true := by decide
theorem cat_ok_3 : catOK 3 = true := by decide
theorem cat_ok_4 : catOK 4 = true := by decide
theorem cat_ok_5 : catOK 5 = true := by decide
theorem cat_ok_6 : catOK 6 = true := by decide
theorem cat_ok_7 : catOK 7 = true := by decide
theorem cat_ok_8 : catOK 8 = true := by decide
theorem cat_ok_9 : catOK 9 = true := by decide
theorem cat_ok_10 : catOK 10 = true := by decide
theorem cat_ok_11 : catOK 11 = true := by decide
theorem cat_ok_12 : catOK 12 = true := by decide
theorem cat_ok_13 : catOK 13 = true := by decide
theorem cat_ok_14 : catOK 14 = true := by decide
theorem cat_ok_15 : catOK 15 = true := by decide
theorem cat_ok (j : Fin 16) : catOK j = true := by
  fin_cases j
  · exact cat_ok_0
  · exact cat_ok_1
  · exact cat_ok_2
  · exact cat_ok_3
  · exact cat_ok_4
  · exact cat_ok_5
  · exact cat_ok_6
  · exact cat_ok_7
  · exact cat_ok_8
  · exact cat_ok_9
  · exact cat_ok_10
  · exact cat_ok_11
  · exact cat_ok_12
  · exact cat_ok_13
  · exact cat_ok_14
  · exact cat_ok_15
theorem native_row_valid (j : Fin 16) :
    (nativeRow j).card = 24 ∧ Anticode (nativeRow j) ∧ ¬ InCylinder (nativeRow j) ∧ ¬ InRadiusOne (nativeRow j) :=
  native_row_valid_of j (cat_ok j)
theorem original_nonlifted_maximum : ∃ F : Finset Perm6, F.card = 24 ∧ Anticode F ∧ ¬ InCylinder F ∧ ¬ InRadiusOne F :=
  ⟨nativeRow 0,native_row_valid 0⟩
end UlamSix
