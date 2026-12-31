import FCSullivanGraphFeedback
namespace FCSullivanGraph
open Finset FCSullivanLocal

-- Positive closed walk exists in the two-vertex digon. Deleting the
-- oriented arc 0→1 must not delete the reverse arc 1→0.
def repairDigon : Digraph (Fin 2) := ⟨fun a b => a≠b⟩

def digonCut : Finset (Fin 2 × Fin 2) := {(0,1)}

theorem digon_cycle : Relation.TransGen repairDigon.Adj 0 0 := by
  have h01 : repairDigon.Adj 0 1 := by
    change (0 : Fin 2) ≠ 1
    decide +kernel
  have h10 : repairDigon.Adj 1 0 := by
    change (1 : Fin 2) ≠ 0
    decide +kernel
  exact (Relation.TransGen.single h01).tail h10

theorem digon_forward_deleted : ¬ (originalDeleteArcs repairDigon digonCut).Adj 0 1 := by
  change ¬ ((0 : Fin 2) ≠ 1 ∧ ((0,1) : Fin 2 × Fin 2) ∉ digonCut)
  decide +kernel

theorem digon_reverse_retained : (originalDeleteArcs repairDigon digonCut).Adj 1 0 := by
  change (1 : Fin 2) ≠ 0 ∧ ((1,0) : Fin 2 × Fin 2) ∉ digonCut
  decide +kernel

theorem digon_cut_acyclic : OriginalAcyclic (originalDeleteArcs repairDigon digonCut) := by
  intro v hp
  have hstrict (a b : Fin 2) (he : (originalDeleteArcs repairDigon digonCut).Adj a b) :
      1-a.val < 1-b.val := by
    revert a b
    change ∀ a b : Fin 2, (a≠b ∧ (a,b) ∉ digonCut) → 1-a.val < 1-b.val
    decide +kernel
  have hh := strict_rank_path _ (fun v : Fin 2 => 1-v.val) hstrict hp
  exact (lt_irrefl _) hh

def tinyOuter : Finset (Fin 3) := {0,2}
def tinyZero : tinyOuter := ⟨0,by decide +kernel⟩
def tinyTwo : tinyOuter := ⟨2,by decide +kernel⟩
def tinyLocalCut : Finset (tinyOuter × tinyOuter) := {(tinyTwo,tinyZero)}

theorem lifted_tiny_cut : ((2,0) : Fin 3 × Fin 3) ∈ liftArcs tinyOuter tinyLocalCut :=
  (lift_arcs_mem tinyOuter tinyLocalCut tinyTwo tinyZero).2 (by simp [tinyLocalCut])

theorem lifted_tiny_card : (liftArcs tinyOuter tinyLocalCut).card=1 := by
  rw [lift_arcs_card]
  simp [tinyLocalCut]

#print axioms original_delete_adj
#print axioms acyclic_empty_deletion
#print axioms nondecreasing_path
#print axioms path_at_level
#print axioms subtype_path_lift
#print axioms lift_arcs_card
#print axioms lift_arcs_mem
#print axioms local_retained_of_global
#print axioms outer_closed_impossible
#print axioms assembled_card_le
#print axioms outer_level_impossible
#print axioms compose_outer_repairs
#print axioms outer_level_card_lt
#print axioms capped_feedback_bound_aux
#print axioms capped_sullivan_feedback
#print axioms original_sullivan_capped_variant
#print axioms digon_cycle
#print axioms digon_forward_deleted
#print axioms digon_reverse_retained
#print axioms digon_cut_acyclic
#print axioms lifted_tiny_cut
#print axioms lifted_tiny_card
end FCSullivanGraph
