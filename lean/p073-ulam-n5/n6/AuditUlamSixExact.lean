import AuditUlamSix
namespace UlamSix
open scoped BigOperators
noncomputable section
theorem original_every_orbit_card (k : Fin 4) : (orbitSet k).card = 120 := by
  rw [original_orbit_sizes]
  fin_cases k <;> decide
#print axioms original_every_orbit_card
#check original_every_orbit_card
end
end UlamSix
