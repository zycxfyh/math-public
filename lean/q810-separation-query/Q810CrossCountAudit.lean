import Q810CrossCount
import Q810CrossAudit

namespace Q810
open SimpleGraph

theorem choice_empty_control :
    (choiceSet (∅ : Finset (Fin 3)) 2).card = 1 := by
  rw [choiceSet_card (∅ : Finset (Fin 3)) 2 (by decide)] <;> rfl

theorem choice_two_control :
    (choiceSet ({0,1} : Finset (Fin 3)) 2).card = 8 := by
  rw [choiceSet_card ({0,1} : Finset (Fin 3)) 2 (by decide)] <;> decide

theorem choice_inside_control :
    (choiceSet ({0} : Finset (Fin 3)) 0).card = 2 :=
  choiceSet_singleton_inside 0

theorem star3_left_rest : nonneighborRest star3 part3 0 = {1} := by
  ext w
  rw [mem_nonneighborRest,Finset.mem_singleton]
  constructor
  · intro h
    have he : w = 0 ∨ w = 1 := by simpa [part3] using h.1
    exact he.elim (fun e => False.elim (h.2.1 e)) id
  · intro he
    subst w
    exact ⟨by decide,by decide,star3_nonadj01⟩

theorem star3_right_rest : nonneighborRest star3 (opposite part3) 2 = ∅ := by
  ext w
  simp only [Finset.notMem_empty,iff_false,mem_nonneighborRest]
  intro h
  have hn := (mem_opposite part3 w).mp h.1
  have h0 : w.val ≠ 0 := by
    intro e
    have h' : w = 0 := Fin.ext e
    exact hn (h'.symm ▸ (by decide : (0 : Fin 3) ∈ part3))
  have h1 : w.val ≠ 1 := by
    intro e
    have h' : w = 1 := Fin.ext e
    exact hn (h'.symm ▸ (by decide : (1 : Fin 3) ∈ part3))
  have he : w = 2 := by
    apply Fin.ext
    have hb := w.isLt
    change w.val = 2
    omega
  exact h.2.1 he

theorem star3_cross_distance_three :
    distance star3 (star3 \ SimpleGraph.edge 0 2) = 3 := by
  rw [cross_delete_distance star3 part3 star3_cross 0 2 (by decide) (by decide),
    star3_left_rest,star3_right_rest,Finset.card_singleton,Finset.card_empty] <;> rfl

theorem top4_cross_distance_one :
    distance Top4 (Top4 \ SimpleGraph.edge 0 2) = 1 :=
  top_cross_delete_one part4 0 2 (by decide) (by decide)

end Q810

-- #print axioms Q810.mem_choiceSet
-- #print axioms Q810.markPoint_injOn
-- #print axioms Q810.choiceSet_union
-- #print axioms Q810.sentinel_marked_disjoint
-- #print axioms Q810.sentinel_card
-- #print axioms Q810.marked_card
-- #print axioms Q810.choiceSet_card
-- #print axioms Q810.choiceSet_singleton_inside
-- #print axioms Q810.queryWithOther_data
-- #print axioms Q810.otherEnd_spec
-- #print axioms Q810.query_eq_of_pair
-- #print axioms Q810.queryWithOther_other
-- #print axioms Q810.chosen_other_ne
-- #print axioms Q810.chosenQuery_kept
-- #print axioms Q810.chosenQuery_pair
-- #print axioms Q810.chosenQuery_other
-- #print axioms Q810.chosenQuery_injective
-- #print axioms Q810.mem_nonneighborRest
-- #print axioms Q810.nonneighbor_not_self
-- #print axioms Q810.nonneighbor_not_outside
-- #print axioms Q810.mem_sideClass
-- #print axioms Q810.sideLift_mem
-- #print axioms Q810.sideLift_surj
-- #print axioms Q810.sideClass_image
-- #print axioms Q810.sideClass_card
-- #print axioms Q810.pivotQuery_data
-- #print axioms Q810.side_of_pair
-- #print axioms Q810.sideClass_inter
-- #print axioms Q810.cross_mismatches_union
-- #print axioms Q810.cross_delete_distance
-- #print axioms Q810.top_nonneighbor_empty
-- #print axioms Q810.top_cross_delete_one
-- #print axioms Q810.choice_empty_control
-- #print axioms Q810.choice_two_control
-- #print axioms Q810.choice_inside_control
-- #print axioms Q810.star3_left_rest
-- #print axioms Q810.star3_right_rest
-- #print axioms Q810.star3_cross_distance_three
-- #print axioms Q810.top4_cross_distance_one
