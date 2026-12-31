import FCSTParityFiniteAudit

namespace IndependentSTFiniteFresh
open FCSTParity
universe u v
variable {S : Type u} {T : Type v}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem literal_second_closing_from_direct (D : S → S → Prop) (A : T → S → Prop)
    [DecidableRel D] [∀ t w, Decidable (A t w)]
    (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hD : ∀ a b, D a b → D b a)
    (hloop : ∀ a, ¬ D a a) (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1)
    (hs : (vertices x p).Nodup) (hc : ∀ v, v ∈ vertices x p)
    (hf : p.head? = some (none,y)) (hl : Legs (attachmentLeg D A) x p)
    (hh : (usedHubs p).Nodup) (hclose : D (endAt x p) x) :
    ∃ j : Incidence S T, ValidState D A x y j.1 ∧
      j.2 ∈ activeMoves D A x j.1 ∧ j.2.2 = x ∧
      j ≠ (p,⟨none,x⟩) ∧ j.1.length = p.length :=
  second_closing_from_direct D A x y p hlen hD hloop he ho
    ⟨hs,hc,hf,hl,hh⟩ hclose

#print axioms literal_second_closing_from_direct
#print axioms FCSTParity.decode_incidence_length
#print axioms FCSTParity.decode_incidence_injective
#print axioms FCSTParity.finite_rotate_decode
#print axioms FCSTParity.finite_rotate_nonclosing
#print axioms FCSTParity.list_last_split
#print axioms FCSTParity.endpoint_internal
#print axioms FCSTParity.active_valid_even
#print axioms FCSTParity.mem_valid_states
#print axioms FCSTParity.mem_finite_options
#print axioms FCSTParity.mem_nonclosing_options
#print axioms FCSTParity.finite_options_even
#print axioms FCSTParity.finite_closing_even
#print axioms FCSTParity.finite_second_closing
#print axioms FCSTParity.list_second_closing
#print axioms FCSTParity.direct_closing_active
#print axioms FCSTParity.second_closing_from_direct
#print axioms FCSTParity.FiniteAudit.old_mem
#print axioms FCSTParity.FiniteAudit.other_mem
#print axioms FCSTParity.FiniteAudit.same_state_two_labels
#print axioms FCSTParity.FiniteAudit.reused_carrier_roundtrip
#print axioms FCSTParity.FiniteAudit.reused_carrier_nonfixed
#print axioms FCSTParity.FiniteAudit.fixture_second_closing
#print axioms FCSTParity.FiniteAudit.fixture_direct_adapter
#print axioms FCSTParity.FiniteAudit.fixture_cycle_valid
#print axioms FCSTParity.FiniteAudit.fixture_cycle_internal_even
#print axioms FCSTParity.FiniteAudit.fixture_even_degree_wrong
end IndependentSTFiniteFresh
