import FCSTParityFlipAudit

namespace IndependentSTFlipFresh
open FCSTParity
universe u v
variable {S : Type u} {T : Type v}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

theorem literal_nonclosing_involution (D : S → S → Prop) (A : T → S → Prop)
    [DecidableRel D] [∀ t w, Decidable (A t w)]
    (x y : S) (p : List (Option T × S)) (m : Move S T)
    (hD : ∀ a b, D a b → D b a) (hloop : ∀ a, ¬ D a a)
    (hs : (vertices x p).Nodup) (hc : ∀ v, v ∈ vertices x p)
    (hf : p.head? = some (none,y)) (hl : Legs (attachmentLeg D A) x p)
    (hh : (usedHubs p).Nodup)
    (hm : m ∈ activeMoves D A x p) (hne : m.2 ≠ x) :
    Nonclosing D A x y (rotateIncidence x (p,m)) ∧
      rotateIncidence x (rotateIncidence x (p,m)) = (p,m) ∧
      rotateIncidence x (p,m) ≠ (p,m) ∧
      (rotateIncidence x (p,m)).1.length = p.length :=
  rotate_nonclosing D A x y (p,m) hD hloop
    ⟨⟨hs,hc,hf,hl,hh⟩,hm,hne⟩

#print axioms literal_nonclosing_involution
#print axioms FCSTParity.vertices_append
#print axioms FCSTParity.endAt_mem_vertices
#print axioms FCSTParity.endAt_mem_arrivals
#print axioms FCSTParity.vertex_source_split
#print axioms FCSTParity.findPivot_of_split
#print axioms FCSTParity.mapSnd_unique
#print axioms FCSTParity.old_source_tag_unique
#print axioms FCSTParity.used_append
#print axioms FCSTParity.used_cons
#print axioms FCSTParity.used_pivot
#print axioms FCSTParity.used_flip
#print axioms FCSTParity.used_drop_nodup
#print axioms FCSTParity.fresh_pivot_label
#print axioms FCSTParity.old_tag_freed
#print axioms FCSTParity.vertices_flip_perm
#print axioms FCSTParity.attachment_symm
#print axioms FCSTParity.raw_label_allowed
#print axioms FCSTParity.flip_state_valid
#print axioms FCSTParity.mem_active
#print axioms FCSTParity.active_last_split
#print axioms FCSTParity.endpoint_flip
#print axioms FCSTParity.rev_flip
#print axioms FCSTParity.old_back_empty
#print axioms FCSTParity.new_back_empty
#print axioms FCSTParity.new_back_cons
#print axioms FCSTParity.inverse_raw
#print axioms FCSTParity.pivot_source_ne_later
#print axioms FCSTParity.inverse_survives
#print axioms FCSTParity.pivot_end_ne_of_tail
#print axioms FCSTParity.flip_nonfixed
#print axioms FCSTParity.flip_known
#print axioms FCSTParity.flip_known_length
#print axioms FCSTParity.flip_known_back
#print axioms FCSTParity.nonclosing_flip
#print axioms FCSTParity.rotate_nonclosing
#print axioms FCSTParity.FlipAudit.fixture_valid
#print axioms FCSTParity.FlipAudit.reused_nonclosing
#print axioms FCSTParity.FlipAudit.relabelled_nonclosing
#print axioms FCSTParity.FlipAudit.released_nonclosing
#print axioms FCSTParity.FlipAudit.reused_result
#print axioms FCSTParity.FlipAudit.relabelled_result
#print axioms FCSTParity.FlipAudit.released_result
#print axioms FCSTParity.FlipAudit.released_hub
#print axioms FCSTParity.FlipAudit.reused_twice
#print axioms FCSTParity.FlipAudit.relabelled_twice
#print axioms FCSTParity.FlipAudit.released_twice
#print axioms FCSTParity.FlipAudit.relabelled_not_fixed
#print axioms FCSTParity.FlipAudit.closing_is_active
#print axioms FCSTParity.FlipAudit.closing_not_nonclosing
#print axioms FCSTParity.FlipAudit.closing_breaks_seam
#print axioms FCSTParity.FlipAudit.reused_inverse_valid
end IndependentSTFlipFresh
