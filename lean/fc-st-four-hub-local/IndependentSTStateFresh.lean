import FCSTParityStateAudit

namespace IndependentSTStateFresh
open FCSTParity

universe u v
variable {S : Type u} {T : Type v}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem literal_used_source (x : S) (p : List (Option T × S)) (t : T)
    (hn : (p.filterMap Prod.fst).Nodup) :
    (earlier x p t).card ≤ 1 ∧
      ((earlier x p t).Nonempty ↔ t ∈ p.filterMap Prod.fst) ∧
      (∀ w ∈ earlier x p t,
        ∃ pre v tail, p = pre ++ (some t,v)::tail ∧ endAt x pre = w) := by
  refine ⟨earlier_card_le_one x p t hn, earlier_nonempty_iff x p t, ?_⟩
  intro w hw
  exact rev_mem_split x p (some t) w ((mem_earlier x p t w).mp hw)

theorem literal_endpoint_options (D : S → S → Prop) (A : T → S → Prop)
    [DecidableRel D] [∀ t w, Decidable (A t w)]
    (x : S) (pre : List (Option T × S)) (k : Option T) (z : S)
    (symm : ∀ a b, D a b → D b a)
    (hl : Legs (attachmentLeg D A) x (pre ++ [(k,z)]))
    (hn : ((pre ++ [(k,z)]).filterMap Prod.fst).Nodup)
    (he : ∀ t, A t z → (neighbors A t).card % 2 = 0)
    (hd : ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1) :
    (⟨k,endAt x pre⟩ : Move S T) ∈ rawMoves D A x (pre ++ [(k,z)]) ∧
      (survivingMoves D A x pre k z).card % 2 = 0 :=
  ⟨last_backtrack_mem D A x pre k z symm hl,
    surviving_moves_even D A x pre k z symm hl hn he hd⟩

#print axioms literal_used_source
#print axioms literal_endpoint_options
#print axioms FCSTParity.used_mem_iff
#print axioms FCSTParity.used_revFrom
#print axioms FCSTParity.reverse_nodup
#print axioms FCSTParity.hub_pair_unique
#print axioms FCSTParity.rev_mem_split
#print axioms FCSTParity.rev_mem_of_split
#print axioms FCSTParity.old_source_leg
#print axioms FCSTParity.old_source_ne_endpoint
#print axioms FCSTParity.mem_earlier
#print axioms FCSTParity.earlier_card_le_one
#print axioms FCSTParity.earlier_nonempty_iff
#print axioms FCSTParity.mem_raw_none
#print axioms FCSTParity.mem_raw_some
#print axioms FCSTParity.raw_move_actual_leg
#print axioms FCSTParity.hub_fiber_odd
#print axioms FCSTParity.odd_fiber_sum
#print axioms FCSTParity.raw_moves_odd
#print axioms FCSTParity.last_backtrack_mem
#print axioms FCSTParity.surviving_moves_even
#print axioms FCSTParity.StateAudit.used_earlier
#print axioms FCSTParity.StateAudit.used_not_later
#print axioms FCSTParity.StateAudit.actual_backtrack
#print axioms FCSTParity.StateAudit.actual_erased
#print axioms FCSTParity.StateAudit.different_tag_survives
#print axioms FCSTParity.StateAudit.exact_counts
#print axioms FCSTParity.StateAudit.unchanged_last_step
end IndependentSTStateFresh
