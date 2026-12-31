import FCSTParityCarrier

/-! Every valid state of at least two steps ends at an internal vertex,
so the actual labelled backtrack-erased choices have even cardinality
under the stipulated attachment-graph degree parity. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v}

theorem list_last_split {α : Type*} (p : List α) (hn : p ≠ []) :
    ∃ pre e, p = pre ++ [e] := by
  induction p with
  | nil => contradiction
  | cons e p ih =>
    by_cases he : p = []
    · subst p
      exact ⟨[],e,rfl⟩
    · obtain ⟨pre,a,hp⟩ := ih he
      exact ⟨e::pre,a,by simp [hp]⟩

variable (D : S → S → Prop) (A : T → S → Prop)

theorem endpoint_internal (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hv : ValidState D A x y p) :
    endAt x p ≠ x ∧ endAt x p ≠ y := by
  cases p with
  | nil => simp at hlen
  | cons e p =>
    have he : e = (none,y) := by simpa using hv.firstStep
    subst e
    have hn : p ≠ [] := by
      intro he
      subst p
      simp at hlen
    have hs : (x :: y :: p.map Prod.snd).Nodup := hv.simple
    have hm := endAt_mem_arrivals y p hn
    constructor
    · intro he
      change endAt y p = x at he
      exact (List.nodup_cons.mp hs).1 (List.mem_cons_of_mem y (he ▸ hm))
    · intro he
      change endAt y p = y at he
      exact (List.nodup_cons.mp (List.nodup_cons.mp hs).2).1 (he ▸ hm)

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

theorem active_valid_even (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hv : ValidState D A x y p)
    (hD : ∀ a b, D a b → D b a)
    (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1) :
    (activeMoves D A x p).card % 2 = 0 := by
  have hi := endpoint_internal D A x y p hlen hv
  have hn : p ≠ [] := by
    intro hp
    subst p
    simp at hlen
  obtain ⟨pre,⟨k,z⟩,hp⟩ := list_last_split p hn
  subst p
  have hz : endAt x (pre ++ [(k,z)]) = z := by simp [endAt_append,endAt]
  rw [hz] at hi
  rw [active_last_split]
  exact surviving_moves_even D A x pre k z hD hv.legs hv.hubs
    (fun t _ => he t) (ho z hi.1 hi.2)

end FCSTParity
