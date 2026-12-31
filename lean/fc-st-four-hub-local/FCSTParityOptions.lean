import FCSTParityState
import FCSTParityCount

/-! Exact finite fibers of the endpoint choices.  Erase one labelled
backtrack, not every choice with the same destination. -/
namespace FCSTParity
open scoped BigOperators
universe u v
variable {S : Type u} {T : Type v}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

abbrev Move (S : Type u) (T : Type v) := Σ _ : Option T, S

def attachmentLeg (D : S → S → Prop) (A : T → S → Prop) :
    Option T → S → S → Prop
  | none, a, b => D a b
  | some t, a, b => a ≠ b ∧ A t a ∧ A t b

variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

def directChoices (z : S) : Finset S := Finset.univ.filter (D z)
def adjacentHubs (z : S) : Finset T := Finset.univ.filter (fun t => A t z)
def neighbors (t : T) : Finset S := Finset.univ.filter (A t)

def hubFiber (x : S) (p : List (Option T × S)) (t : T) : Finset S :=
  if (earlier x p t).card = 0 then (neighbors A t).erase (endAt x p)
  else earlier x p t

def moveFiber (x : S) (p : List (Option T × S)) : Option T → Finset S
  | none => directChoices D (endAt x p)
  | some t => hubFiber A x p t

def hubTags (x : S) (p : List (Option T × S)) : Finset (Option T) :=
  (adjacentHubs A (endAt x p)).image some

def rawMoves (x : S) (p : List (Option T × S)) : Finset (Move S T) :=
  (insert none (hubTags A x p)).sigma (moveFiber D A x p)

theorem mem_raw_none (x : S) (p : List (Option T × S)) (w : S) :
    (⟨none,w⟩ : Move S T) ∈ rawMoves D A x p ↔ D (endAt x p) w := by
  simp [rawMoves, moveFiber, directChoices]

theorem mem_raw_some (x : S) (p : List (Option T × S)) (t : T) (w : S) :
    (⟨some t,w⟩ : Move S T) ∈ rawMoves D A x p ↔
      A t (endAt x p) ∧ w ∈ hubFiber A x p t := by
  simp [rawMoves, hubTags, adjacentHubs, moveFiber]

theorem raw_move_actual_leg (x : S) (p : List (Option T × S))
    (hs : (x :: p.map Prod.snd).Nodup) (hl : Legs (attachmentLeg D A) x p)
    (k : Option T) (w : S) (h : (⟨k,w⟩ : Move S T) ∈ rawMoves D A x p) :
    attachmentLeg D A k (endAt x p) w := by
  cases k with
  | none => exact (mem_raw_none D A x p w).mp h
  | some t =>
    obtain ⟨hz,hw⟩ := (mem_raw_some D A x p t w).mp h
    unfold hubFiber at hw
    split at hw
    · obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hw
      exact ⟨Ne.symm hne,hz,by simpa [neighbors] using ha⟩
    · have hr := (mem_earlier x p t w).mp hw
      obtain ⟨v,hv⟩ := old_source_leg (attachmentLeg D A) x p hl (some t) w hr
      exact ⟨Ne.symm (old_source_ne_endpoint x p hs (some t) w hr),hz,hv.2.1⟩

theorem hub_fiber_odd (x : S) (p : List (Option T × S)) (t : T)
    (hn : (usedHubs p).Nodup) (ha : A t (endAt x p))
    (he : (neighbors A t).card % 2 = 0) :
    (hubFiber A x p t).card % 2 = 1 := by
  unfold hubFiber
  split
  · have hm : endAt x p ∈ neighbors A t := by simpa [neighbors] using ha
    have hc := Finset.card_erase_add_one hm
    omega
  · have hc := earlier_card_le_one x p t hn
    rename_i hnz
    omega

theorem odd_fiber_sum {α : Type*} (s : Finset α) (f : α → Nat)
    (ho : ∀ a ∈ s, f a % 2 = 1) :
    (∑ a ∈ s, f a) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := ho a (Finset.mem_insert_self a s)
    have h2 := ih (fun z hz => ho z (Finset.mem_insert_of_mem hz))
    omega

/-- For this endpoint, its direct degree plus attachment degree is odd,
and all adjacent hubs have even degree in the attachment graph. -/
theorem raw_moves_odd (x : S) (p : List (Option T × S))
    (hn : (usedHubs p).Nodup)
    (he : ∀ t, A t (endAt x p) → (neighbors A t).card % 2 = 0)
    (hd : ((directChoices D (endAt x p)).card +
      (adjacentHubs A (endAt x p)).card) % 2 = 1) :
    (rawMoves D A x p).card % 2 = 1 := by
  have hn0 : (none : Option T) ∉ hubTags A x p := by simp [hubTags]
  have hcard : (hubTags A x p).card = (adjacentHubs A (endAt x p)).card := by
    unfold hubTags
    exact Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)
  have hs := odd_fiber_sum (hubTags A x p) (fun k => (moveFiber D A x p k).card)
    (by
      intro k hk
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
      have ha : A t (endAt x p) := by simpa [adjacentHubs] using ht
      exact hub_fiber_odd A x p t hn ha (he t ha))
  rw [rawMoves, Finset.card_sigma, Finset.sum_insert hn0]
  change ((directChoices D (endAt x p)).card +
    ∑ k ∈ hubTags A x p, (moveFiber D A x p k).card) % 2 = 1
  omega

/-- The previous edge of a supplied nonempty state is a real choice. -/
theorem last_backtrack_mem (x : S) (pre : List (Option T × S))
    (k : Option T) (z : S)
    (symm : ∀ a b, D a b → D b a)
    (hl : Legs (attachmentLeg D A) x (pre ++ [(k,z)])) :
    (⟨k,endAt x pre⟩ : Move S T) ∈ rawMoves D A x (pre ++ [(k,z)]) := by
  have hz : endAt x (pre ++ [(k,z)]) = z := by simp [endAt_append, endAt]
  have he := (legs_append (attachmentLeg D A) x pre [(k,z)]).mp hl
  have hleg : attachmentLeg D A k (endAt x pre) z := he.2.1
  cases k with
  | none =>
    apply (mem_raw_none D A x _ _).mpr
    rw [hz]
    exact symm _ _ hleg
  | some t =>
    apply (mem_raw_some D A x _ _ _).mpr
    refine ⟨?_, ?_⟩
    · rw [hz]
      exact hleg.2.2
    · have hr : (some t,endAt x pre) ∈ revFrom x (pre ++ [(some t,z)]) := by
        simpa using rev_mem_of_split x pre (some t) z []
      have hm := (mem_earlier x (pre ++ [(some t,z)]) t _).mpr hr
      have hpos := Finset.card_pos.mpr ⟨_,hm⟩
      exact by simp only [hubFiber, if_neg (Nat.ne_of_gt hpos)]; exact hm

def survivingMoves (x : S) (pre : List (Option T × S)) (k : Option T) (z : S) :
    Finset (Move S T) :=
  (rawMoves D A x (pre ++ [(k,z)])).erase ⟨k,endAt x pre⟩

theorem surviving_moves_even (x : S) (pre : List (Option T × S))
    (k : Option T) (z : S)
    (symm : ∀ a b, D a b → D b a)
    (hl : Legs (attachmentLeg D A) x (pre ++ [(k,z)]))
    (hn : (usedHubs (pre ++ [(k,z)])).Nodup)
    (he : ∀ t, A t z → (neighbors A t).card % 2 = 0)
    (hd : ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1) :
    (survivingMoves D A x pre k z).card % 2 = 0 := by
  have hz : endAt x (pre ++ [(k,z)]) = z := by simp [endAt_append, endAt]
  have ho := raw_moves_odd D A x (pre ++ [(k,z)]) hn
    (by simpa [hz] using he) (by simpa [hz] using hd)
  have hback := last_backtrack_mem D A x pre k z symm hl
  have hc := Finset.card_erase_add_one hback
  change ((rawMoves D A x (pre ++ [(k,z)])).erase ⟨k,endAt x pre⟩).card % 2 = 0
  omega

end FCSTParity
