import OPL168FiniteVerifier
open OPL168

#print axioms ideal_discrete_iff
#print axioms fixed_columns_bounded_iff
#print axioms rational_grid_bounded_iff
#print axioms rationalGridDecidable

def oneEdge (p c : Fin 2) : Prop := p=0 ∧ c=1
instance : DecidableRel oneEdge := fun _ _ => by unfold oneEdge; infer_instance
def noOrder (_ _ _ : Fin 2) : Prop := False
instance : ∀ p c d, Decidable (noOrder p c d) := fun _ _ _ => by unfold noOrder; infer_instance

example : HeightBound 2 1 = 2 := by decide
example : IdealDiscrete oneEdge noOrder (fun _ => 0)
    (fun i => if i=0 then 1 else 0) := by decide
example : ¬ IdealDiscrete oneEdge noOrder (fun _ => 0) (fun _ => 0) := by decide
example : BoundedGridExists 2 1 oneEdge noOrder := by decide

-- The exported original rational-grid decision delegates to the finite search.
example : ∃ x : Fin 2 → Fin 1, ∃ y : PosFun 2,
    GeometricIdeal oneEdge noOrder (fun i => (x i).val) y := by
  letI := rationalGridDecidable 2 1 (by decide) oneEdge noOrder
  decide
