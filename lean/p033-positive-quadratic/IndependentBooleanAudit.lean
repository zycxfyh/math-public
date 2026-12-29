import BooleanSupportDescent
namespace PositiveQuadratic.ConstantsCandidate

/-- Coordinate 0 vanishes; coordinate 1 copies it; coordinate 2 is
a constant plus the product of itself and coordinate 0. -/
def supportControl : RawSupport (ι := Fin 3) where
  C := {2}
  L i := if i=1 then {0} else ∅
  Q i := if i=2 then {(2,0)} else ∅

theorem control_live_two : supportControl.live 2 = {2} := by decide
theorem control_active_two : supportControl.active 2 = ∅ := by decide
theorem control_one_not_stable : supportControl.live 1 ≠ supportControl.live 2 := by decide
theorem control_constant_not_dead : (2:Fin 3) ∈ supportControl.live 2 ∧
    (2:Fin 3) ∉ supportControl.active 2 := by decide

#check RawSupport.joint_stabilization
#print axioms RawSupport.joint_stabilization
#print axioms control_live_two
#print axioms control_active_two
#print axioms control_one_not_stable
#print axioms control_constant_not_dead
end PositiveQuadratic.ConstantsCandidate
