-- UNCOMPILED concrete finite metric controls.
import OPL362CliqueSeparator
namespace GeodeticClique
def diamondDist (x y : Fin 4) : Nat :=
  if x = y then 0 else if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 2 else 1
def c5Dist (x y : Fin 5) : Nat :=
  let k := max x.val y.val - min x.val y.val
  min k (5-k)
def c5Edge (x : Fin 5) : Prop := x = 0 ∨ x = 1
instance (x : Fin 5) : Decidable (c5Edge x) := by unfold c5Edge; infer_instance
instance {V : Type*} (d : V → V → Nat) (x z a : V) :
    Decidable (InInterval d x z a) := by unfold InInterval; infer_instance
instance {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → Nat) :
    Decidable (IntervalChain d) := by unfold IntervalChain; infer_instance
instance {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → Nat)
    (S : V → Prop) [DecidablePred S] (x : V) :
    Decidable (Equidistant d S x) := by unfold Equidistant; infer_instance
instance {V : Type*} [Fintype V] [DecidableEq V] (d : V → V → Nat)
    (S : V → Prop) [DecidablePred S] (x p : V) :
    Decidable (Nearest d S x p) := by unfold Nearest; infer_instance
example : ¬ IntervalChain diamondDist := by decide
example : IntervalChain c5Dist := by decide
example : Equidistant c5Dist c5Edge 3 := by decide
example : Nearest c5Dist c5Edge 3 0 ∧ Nearest c5Dist c5Edge 3 1 := by decide
#print axioms two_nearest_all
#print axioms adjacent_unique_gate
#print axioms no_two_equidistant_cross
#print axioms shortest_support_chain
#print axioms graph_interval_chain
#print axioms component_equidistant
#print axioms graph_nearest
#print axioms graph_component_equidistant
#print axioms no_two_attached_regions
end GeodeticClique