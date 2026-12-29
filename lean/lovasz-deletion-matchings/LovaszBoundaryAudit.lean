import LovaszBoundaryLift
import Mathlib.Tactic.FinCases

namespace LovaszMin.BoundaryComponents
def p4 (x : Fin 4) : Fin 4 := if x=0 then 1 else if x=1 then 0 else x
def q4 (x : Fin 4) : Fin 4 := if x=1 then 2 else if x=2 then 1 else x
theorem p4_inv : Function.Involutive p4 := by intro x; fin_cases x <;> decide
theorem q4_inv : Function.Involutive q4 := by intro x; fin_cases x <;> decide

local notation "H4" => unionGraph p4 q4 p4_inv q4_inv
theorem zero_active : Active p4 q4 0 :=
  ⟨Or.inr rfl,by intro h; have he:=h.1; change (1:Fin 4)=0 at he; contradiction⟩
theorem zero_two_reachable : (H4).Reachable 0 2 :=
  (show (H4).Adj 0 1 from ⟨by decide,Or.inl rfl⟩).reachable.trans
    (show (H4).Adj 1 2 from ⟨by decide,Or.inr rfl⟩).reachable
example : endpointMate p4 q4 p4_inv q4_inv 0=2 :=
  (endpointMate_unique p4 q4 p4_inv q4_inv 0 2 zero_active (by decide)
    (Or.inl rfl) zero_two_reachable).symm
example : endpointMate p4 q4 p4_inv q4_inv 3=3 :=
  (endpointMate_fixed p4 q4 p4_inv q4_inv 3).mpr (fun h=>h.2 ⟨rfl,rfl⟩)
example : ¬(H4).Reachable 0 3 := by
  intro h
  have hact := reached_boundary_active p4 q4 p4_inv q4_inv (show (0:Fin 4)≠3 by decide) (Or.inl rfl) h
  exact hact.2 ⟨rfl,rfl⟩

#print axioms BasisCatalog.shared_pair_path_exists
#print axioms BasisCatalog.shared_outside_pair
#print axioms exactly_two_boundaries
#print axioms endpointMate_involutive
#print axioms original_compressed_boundary
#print axioms lift_selected_components
end LovaszMin.BoundaryComponents
