import FCSullivanGraphFeedbackAudit
namespace IndependentSullivanFeedbackFresh
open Finset FCSullivanGraph

-- Re-state the exact original FC conclusion and expand the additional
-- hypothesis as a finite cardinality of literal non-neighbors.
theorem literal_capped_sullivan {V : Type} [Fintype V] (G : Digraph V)
    (k : Nat) (hk : 3 ≤ k)
    (hf : ∀ (n : Nat) (p : Fin (n+1) → V), n < k+3 →
      (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
      ¬ G.Adj (p (Fin.last n)) (p 0))
    (hcap : ∀ v : V, ((by classical exact ((Finset.univ : Finset V).filter
      (fun w => w≠v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w v))) : Finset V).card ≤ k+2) :
    ∃ F : Finset (V × V),
      (k+4)*(k+1)*F.card ≤ 2*(G.toSimpleGraphInclusiveᶜ).edgeSet.ncard ∧
      (∀ v, ¬ Relation.TransGen (fun a b => G.Adj a b ∧ (a,b) ∉ F) v v) :=
  original_sullivan_capped_variant G k hk hf hcap

theorem literal_m_bound {V : Type} [Fintype V] (G : Digraph V)
    (m : Nat) (hm : 6 ≤ m) (hf : OriginalFree G m)
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∃ F : Finset (V × V),
      (m+1)*(m-2)*F.card ≤ 2*(G.toSimpleGraphInclusiveᶜ).edgeSet.ncard ∧
      (∀ v, ¬ Relation.TransGen (fun a b => G.Adj a b ∧ (a,b) ∉ F) v v) :=
  capped_sullivan_feedback G m hm hf hcap

theorem actual_deletion_control : (originalDeleteArcs repairDigon digonCut).Adj 1 0 ∧
    ¬ (originalDeleteArcs repairDigon digonCut).Adj 0 1 ∧
    OriginalAcyclic (originalDeleteArcs repairDigon digonCut) :=
  ⟨digon_reverse_retained,digon_forward_deleted,digon_cut_acyclic⟩
#print axioms FCSullivanGraph.original_delete_adj
#print axioms FCSullivanGraph.acyclic_empty_deletion
#print axioms FCSullivanGraph.nondecreasing_path
#print axioms FCSullivanGraph.path_at_level
#print axioms FCSullivanGraph.subtype_path_lift
#print axioms FCSullivanGraph.lift_arcs_card
#print axioms FCSullivanGraph.lift_arcs_mem
#print axioms FCSullivanGraph.local_retained_of_global
#print axioms FCSullivanGraph.outer_closed_impossible
#print axioms FCSullivanGraph.assembled_card_le
#print axioms FCSullivanGraph.outer_level_impossible
#print axioms FCSullivanGraph.compose_outer_repairs
#print axioms FCSullivanGraph.outer_level_card_lt
#print axioms FCSullivanGraph.capped_feedback_bound_aux
#print axioms FCSullivanGraph.capped_sullivan_feedback
#print axioms FCSullivanGraph.original_sullivan_capped_variant
#print axioms FCSullivanGraph.digon_cycle
#print axioms FCSullivanGraph.digon_forward_deleted
#print axioms FCSullivanGraph.digon_reverse_retained
#print axioms FCSullivanGraph.digon_cut_acyclic
#print axioms FCSullivanGraph.lifted_tiny_cut
#print axioms FCSullivanGraph.lifted_tiny_card
#print axioms literal_capped_sullivan
#print axioms literal_m_bound
#print axioms actual_deletion_control
end IndependentSullivanFeedbackFresh
