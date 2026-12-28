import OriginalCover4
namespace CubeCover4
theorem control_valid_singleton : check actualTable 1 [0] = true := by decide
theorem control_wrong_target : check actualTable 2 [0] = false := by decide
theorem control_empty_missing : check actualTable 1 [] = false := by decide
theorem control_zero_normal : goodTable (.leaf 65535 ⟨0,0,0,0,0⟩) = false := by decide
theorem control_empty_target : check actualTable 0 [] = true := by decide
theorem control_three_missing_singleton :
    ¬ OriginalExactCover (RealCube \ {realPoint 0}) 3 :=
  original_missing_singleton_lower (realPoint 0) (realPoint_cube 0)
#print axioms control_valid_singleton
#print axioms control_wrong_target
#print axioms control_empty_missing
#print axioms control_zero_normal
#print axioms control_empty_target
#print axioms control_three_missing_singleton
end CubeCover4

