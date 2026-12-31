import FCSTParityCarrierEven

/-! Pair the actual finite nonclosing incidences. A known closing
incidence has a distinct second closing incidence; no detour or
uniqueness of the hub-free closure is asserted here. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v} {n : Nat}
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

noncomputable def validStates (x y : S) (n : Nat) : Finset (CarrierState S T n) := by
  classical
  exact Finset.univ.filter (fun p => ValidState D A x y p.toList)

theorem mem_valid_states (x y : S) (p : CarrierState S T n) :
    p ∈ validStates D A x y n ↔ ValidState D A x y p.toList := by
  classical
  simp [validStates]

noncomputable def finiteOptions (x y : S) (n : Nat) :
    Finset (CarrierIncidence S T n) :=
  (validStates D A x y n).sigma (fun p => activeMoves D A x p.toList)

theorem mem_finite_options (x y : S) (i : CarrierIncidence S T n) :
    i ∈ finiteOptions D A x y n ↔
      ValidState D A x y i.1.toList ∧ i.2 ∈ activeMoves D A x i.1.toList := by
  rw [finiteOptions,Finset.mem_sigma,mem_valid_states]

def isClosing (x : S) (i : CarrierIncidence S T n) : Prop := i.2.2 = x

instance (x : S) : DecidablePred (fun i : CarrierIncidence S T n => isClosing x i) := fun i =>
  inferInstanceAs (Decidable (i.2.2 = x))

theorem mem_nonclosing_options (x y : S) (i : CarrierIncidence S T n) :
    i ∈ (finiteOptions D A x y n).filter (fun j => ¬ isClosing x j) ↔
      Nonclosing D A x y (decodeIncidence i) := by
  constructor
  · intro h
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hv,ha⟩ := (mem_finite_options D A x y i).mp hm
    exact ⟨hv,ha,hc⟩
  · rintro ⟨hv,ha,hc⟩
    exact Finset.mem_filter.mpr ⟨(mem_finite_options D A x y i).mpr ⟨hv,ha⟩,hc⟩

theorem finite_options_even (x y : S) (n : Nat) (hlen : 2 ≤ n)
    (hD : ∀ a b, D a b → D b a)
    (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1) :
    (finiteOptions D A x y n).card % 2 = 0 := by
  unfold finiteOptions
  apply even_options
  intro p hp
  have hv := (mem_valid_states D A x y p).mp hp
  have hl : 2 ≤ p.toList.length := by
    change 2 ≤ p.1.length
    rw [p.2]
    exact hlen
  exact active_valid_even D A x y p.toList hl hv hD he ho

theorem finite_closing_even (x y : S) (n : Nat) (hlen : 2 ≤ n)
    (hD : ∀ a b, D a b → D b a) (hloop : ∀ a, ¬ D a a)
    (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1) :
    ((finiteOptions D A x y n).filter (isClosing x)).card % 2 = 0 := by
  have hev := finite_options_even D A x y n hlen hD he ho
  have hnon := paired_card_even ((finiteOptions D A x y n).filter (fun i => ¬ isClosing x i))
    (finiteRotate x)
    (fun i hi => (mem_nonclosing_options D A x y (finiteRotate x i)).mpr
      (finite_rotate_nonclosing D A x y i hD hloop
        ((mem_nonclosing_options D A x y i).mp hi)).1)
    (fun i hi => (finite_rotate_nonclosing D A x y i hD hloop
      ((mem_nonclosing_options D A x y i).mp hi)).2.1)
    (fun i hi => (finite_rotate_nonclosing D A x y i hD hloop
      ((mem_nonclosing_options D A x y i).mp hi)).2.2)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := finiteOptions D A x y n) (isClosing x)
  omega

theorem finite_second_closing (x y : S) (n : Nat) (hlen : 2 ≤ n)
    (hD : ∀ a b, D a b → D b a) (hloop : ∀ a, ¬ D a a)
    (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1)
    (old : CarrierIncidence S T n)
    (hold : old ∈ finiteOptions D A x y n) (hc : isClosing x old) :
    ∃ other ∈ finiteOptions D A x y n, isClosing x other ∧ other ≠ old := by
  have hev := finite_closing_even D A x y n hlen hD hloop he ho
  let cs := (finiteOptions D A x y n).filter (isClosing x)
  have hc0 : old ∈ cs := Finset.mem_filter.mpr ⟨hold,hc⟩
  have hpos : 0 < cs.card := Finset.card_pos.mpr ⟨old,hc0⟩
  have hcard := Finset.card_erase_add_one hc0
  have hpos' : 0 < (cs.erase old).card := by
    change cs.card % 2 = 0 at hev
    omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos'
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hj
  exact ⟨j,(Finset.mem_filter.mp hmem).1,(Finset.mem_filter.mp hmem).2,hne⟩

/-- Actual list-level second closing incidence with the original
protected seam and all exact state invariants. The distinct witness is
an incidence (state together with its closing label and destination). -/
theorem list_second_closing (x y : S) (p : List (Option T × S)) (m : Move S T)
    (hlen : 2 ≤ p.length) (hD : ∀ a b, D a b → D b a)
    (hloop : ∀ a, ¬ D a a) (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1)
    (hv : ValidState D A x y p) (hm : m ∈ activeMoves D A x p) (hc : m.2 = x) :
    ∃ j : Incidence S T, ValidState D A x y j.1 ∧
      j.2 ∈ activeMoves D A x j.1 ∧ j.2.2 = x ∧
      j ≠ (p,m) ∧ j.1.length = p.length := by
  let old : CarrierIncidence S T p.length := ⟨⟨p,rfl⟩,m⟩
  have hold : old ∈ finiteOptions D A x y p.length :=
    (mem_finite_options D A x y old).mpr ⟨hv,hm⟩
  obtain ⟨j,hj,hclose,hne⟩ :=
    finite_second_closing D A x y p.length hlen hD hloop he ho old hold hc
  have hg := (mem_finite_options D A x y j).mp hj
  refine ⟨decodeIncidence j,hg.1,hg.2,hclose,?_,decode_incidence_length j⟩
  intro h
  apply hne
  exact decode_incidence_injective (show decodeIncidence j = decodeIncidence old from h)

/-- A direct closing edge to x is a surviving option for a simple
state with at least two steps. The previous vertex cannot be x. -/
theorem direct_closing_active (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hv : ValidState D A x y p)
    (hc : D (endAt x p) x) : (⟨none,x⟩ : Move S T) ∈ activeMoves D A x p := by
  apply (mem_active D A x p _).mpr
  refine ⟨(mem_raw_none D A x p x).mpr hc,?_⟩
  have hn : p ≠ [] := by
    intro he
    subst p
    simp at hlen
  obtain ⟨pre,⟨k,z⟩,hp⟩ := list_last_split p hn
  subst p
  have hpre : pre ≠ [] := by
    intro he
    subst pre
    simp at hlen
  have hw : endAt x pre ≠ x := by
    have hm := endAt_mem_arrivals x pre hpre
    have hs : (x :: (pre ++ [(k,z)]).map Prod.snd).Nodup := hv.simple
    intro he
    apply (List.nodup_cons.mp hs).1
    rw [List.map_append]
    exact List.mem_append.mpr (Or.inl (he ▸ hm))
  rw [old_back_empty]
  intro he
  exact hw (congrArg (fun m : Move S T => m.2) (Option.some.inj he))

/-- Start from an actual direct closing edge, not an assumed
existence of a previously qualified closing incidence. -/
theorem second_closing_from_direct (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hD : ∀ a b, D a b → D b a)
    (hloop : ∀ a, ¬ D a a) (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1)
    (hv : ValidState D A x y p) (hc : D (endAt x p) x) :
    ∃ j : Incidence S T, ValidState D A x y j.1 ∧
      j.2 ∈ activeMoves D A x j.1 ∧ j.2.2 = x ∧
      j ≠ (p,⟨none,x⟩) ∧ j.1.length = p.length :=
  list_second_closing D A x y p ⟨none,x⟩ hlen hD hloop he ho hv
    (direct_closing_active D A x y p hlen hv hc) rfl

end FCSTParity
