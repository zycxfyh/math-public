import FCSTParityFiniteCount

/-! A direct cycle (or any supplied loopless direct graph of degree at
most two) has at most one hub-free labelled state of the prescribed
length and protected first step. The second closing must use a hub. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

theorem direct_next_unique (v a b c : S)
    (hdeg : (directChoices D v).card ≤ 2)
    (ha : D v a) (hb : D v b) (hc : D v c)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  by_contra hbc
  have hsub : ({a,b,c} : Finset S) ⊆ directChoices D v := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · simpa [directChoices] using ha
    · simpa [directChoices] using hb
    · simpa [directChoices] using hc
  have hcard : ({a,b,c} : Finset S).card = 3 := by
    simp [Ne.symm hba,Ne.symm hca,hbc]
  have hle := Finset.card_le_card hsub
  omega

theorem direct_tail_unique
    (hD : ∀ a b, D a b → D b a)
    (hdeg : ∀ v, (directChoices D v).card ≤ 2)
    (a v : S) (p q : List (Option T × S))
    (ha : D v a)
    (hp : (a :: vertices v p).Nodup)
    (hq : (a :: vertices v q).Nodup)
    (hlp : Legs (attachmentLeg D A) v p)
    (hlq : Legs (attachmentLeg D A) v q)
    (hup : usedHubs p = []) (huq : usedHubs q = [])
    (hlen : p.length = q.length) : p = q := by
  induction p generalizing a v q with
  | nil =>
    cases q with
    | nil => rfl
    | cons e q => simp at hlen
  | cons e p ih =>
    rcases e with ⟨k,b⟩
    cases q with
    | nil => simp at hlen
    | cons e q =>
      rcases e with ⟨l,c⟩
      cases k with
      | some t => simp [used_cons,tagList] at hup
      | none =>
        cases l with
        | some t => simp [used_cons,tagList] at huq
        | none =>
          have hp' : (a :: v :: b :: p.map Prod.snd).Nodup := hp
          have hq' : (a :: v :: c :: q.map Prod.snd).Nodup := hq
          have hba : b ≠ a := fun h =>
            (List.nodup_cons.mp hp').1 (by simp [h])
          have hca : c ≠ a := fun h =>
            (List.nodup_cons.mp hq').1 (by simp [h])
          have hbp : D v b := hlp.1
          have hcq : D v c := hlq.1
          have he := direct_next_unique D v a b c (hdeg v) ha hbp hcq hba hca
          subst c
          have ht : p = q := ih v b q (hD _ _ hbp)
            (List.nodup_cons.mp hp').2 (List.nodup_cons.mp hq').2
            hlp.2 hlq.2
            (by simpa [used_cons,tagList] using hup)
            (by simpa [used_cons,tagList] using huq)
            (by simpa using hlen)
          rw [ht]

theorem hub_free_state_unique
    (hD : ∀ a b, D a b → D b a)
    (hdeg : ∀ v, (directChoices D v).card ≤ 2)
    (x y : S) (p q : List (Option T × S))
    (hp : ValidState D A x y p) (hq : ValidState D A x y q)
    (hup : usedHubs p = []) (huq : usedHubs q = [])
    (hlen : p.length = q.length) : p = q := by
  cases p with
  | nil => have h := hp.firstStep; simp at h
  | cons e p =>
    cases q with
    | nil => simp at hlen
    | cons f q =>
      have he : e = (none,y) := by simpa using hp.firstStep
      have hf : f = (none,y) := by simpa using hq.firstStep
      subst e
      subst f
      have hxy : D x y := hp.legs.1
      have ht := direct_tail_unique D A hD hdeg x y p q (hD _ _ hxy)
        hp.simple hq.simple hp.legs.2 hq.legs.2
        (by simpa [used_cons,tagList] using hup)
        (by simpa [used_cons,tagList] using huq)
        (by simpa using hlen)
      rw [ht]

theorem closing_hub_fresh (x y : S) (p : List (Option T × S))
    (hv : ValidState D A x y p) (t : T)
    (hm : (⟨some t,x⟩ : Move S T) ∈ activeMoves D A x p) :
    t ∉ usedHubs p := by
  intro hu
  have hr := (mem_active D A x p _).mp hm
  have hf := ((mem_raw_some D A x p t x).mp hr.1).2
  have hpos := Finset.card_pos.mpr ((earlier_nonempty_iff x p t).mpr hu)
  simp only [hubFiber,if_neg (Nat.ne_of_gt hpos)] at hf
  have hsome := (mem_earlier x p t x).mp hf
  cases p with
  | nil => simp [usedHubs] at hu
  | cons e p =>
    have he : e = (none,y) := by simpa using hv.firstStep
    subst e
    have hnone : (none,x) ∈ revFrom x ((none,y)::p) := by
      simpa [endAt] using rev_mem_of_split x ([] : List (Option T × S)) none y p
    have hbad := old_source_tag_unique x ((none,y)::p) hv.simple
      (some t) none x hsome hnone
    cases hbad

theorem second_closing_uses_hub (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hD : ∀ a b, D a b → D b a)
    (hloop : ∀ a, ¬ D a a) (hdeg : ∀ v, (directChoices D v).card ≤ 2)
    (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1)
    (hv : ValidState D A x y p) (hup : usedHubs p = [])
    (hc : D (endAt x p) x) :
    ∃ j : Incidence S T, ValidState D A x y j.1 ∧
      j.2 ∈ activeMoves D A x j.1 ∧ j.2.2 = x ∧
      j.1.length = p.length ∧ (usedHubs j.1 ≠ [] ∨ j.2.1 ≠ none) := by
  obtain ⟨j,hv',hm,hc',hne,hl⟩ :=
    second_closing_from_direct D A x y p hlen hD hloop he ho hv hc
  refine ⟨j,hv',hm,hc',hl,?_⟩
  by_contra h
  have hu : usedHubs j.1 = [] := by
    by_contra hne
    exact h (Or.inl hne)
  have hk : j.2.1 = none := by
    by_contra hne
    exact h (Or.inr hne)
  have hpq := hub_free_state_unique D A hD hdeg x y j.1 p hv' hv hu hup hl
  apply hne
  rcases j with ⟨q,⟨k,w⟩⟩
  change q = p at hpq
  change k = none at hk
  change w = x at hc'
  subst q
  subst k
  subst w
  rfl

end FCSTParity
