import FCSTParityRotate
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! One local state invariant for the attachment lollipop.  A used hub
has exactly one earlier endpoint, not an arbitrary endpoint of its old leg. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v}

def usedHubs (p : List (Option T × S)) : List T :=
  p.filterMap Prod.fst

theorem used_mem_iff (p : List (Option T × S)) (t : T) :
    t ∈ usedHubs p ↔ ∃ w, (some t, w) ∈ p := by
  constructor
  · intro h
    obtain ⟨⟨k,w⟩, hm, hk⟩ := List.mem_filterMap.mp h
    change k = some t at hk
    subst k
    exact ⟨w, hm⟩
  · rintro ⟨w, hw⟩
    exact List.mem_filterMap.mpr ⟨(some t,w), hw, rfl⟩

theorem used_revFrom (x : S) (p : List (Option T × S)) :
    usedHubs (revFrom x p) = (usedHubs p).reverse := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k,v⟩
    have hh := ih v
    change (revFrom v p).filterMap Prod.fst = (p.filterMap Prod.fst).reverse at hh
    cases k <;> simp [usedHubs, revFrom, hh]

theorem reverse_nodup {α : Type*} {l : List α} (h : l.Nodup) :
    l.reverse.Nodup := by
  change l.reverse.Pairwise (· ≠ ·)
  rw [List.pairwise_reverse]
  exact h.imp (fun hne => Ne.symm hne)

theorem hub_pair_unique (p : List (Option T × S)) (t : T) (a b : S)
    (h : (usedHubs p).Nodup) (ha : (some t,a) ∈ p) (hb : (some t,b) ∈ p) :
    a = b := by
  induction p with
  | nil => simp at ha
  | cons e p ih =>
    rcases e with ⟨k,w⟩
    cases k with
    | none =>
      exact ih (by simpa [usedHubs] using h)
        (by simpa using ha) (by simpa using hb)
    | some k =>
      have h' : k ∉ usedHubs p ∧ (usedHubs p).Nodup := by
        simpa [usedHubs] using h
      rcases List.mem_cons.mp ha with ha|ha
      · have hka : k = t := (Option.some.inj (Prod.mk.inj ha).1).symm
        subst k
        have haw : a = w := (Prod.mk.inj ha).2
        rcases List.mem_cons.mp hb with hb|hb
        · exact haw.trans (Prod.mk.inj hb).2.symm
        · exact False.elim (h'.1 ((used_mem_iff p t).mpr ⟨b,hb⟩))
      · have hm : t ∈ usedHubs p := (used_mem_iff p t).mpr ⟨a,ha⟩
        rcases List.mem_cons.mp hb with hb|hb
        · have hkb : t = k := Option.some.inj (Prod.mk.inj hb).1
          rw [hkb] at hm
          exact False.elim (h'.1 hm)
        · exact ih h'.2 ha hb

theorem rev_mem_split {L : Type*} (x : S) (p : List (L × S))
    (k : L) (w : S) (h : (k,w) ∈ revFrom x p) :
    ∃ pre v tail, p = pre ++ (k,v)::tail ∧ endAt x pre = w := by
  induction p generalizing x with
  | nil => simp [revFrom] at h
  | cons e p ih =>
    rcases e with ⟨l,v⟩
    rw [revFrom] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨pre,u,tail,hp,hw⟩ := ih v h
      exact ⟨(l,v)::pre,u,tail,by simp [hp],by simpa [endAt] using hw⟩
    · have he : (k,w) = (l,x) := by simpa using h
      have hk := (Prod.mk.inj he).1
      have hw := (Prod.mk.inj he).2
      subst l
      subst x
      exact ⟨[],v,p,rfl,rfl⟩

theorem rev_mem_of_split {L : Type*} (x : S) (pre : List (L × S))
    (k : L) (v : S) (tail : List (L × S)) :
    (k,endAt x pre) ∈ revFrom x (pre ++ (k,v)::tail) := by
  rw [revFrom_append]
  exact List.mem_append.mpr (Or.inl (by simp [revFrom]))

theorem old_source_leg {L : Type*} (R : L → S → S → Prop)
    (x : S) (p : List (L × S)) (h : Legs R x p) (k : L) (w : S)
    (hw : (k,w) ∈ revFrom x p) : ∃ v, R k w v := by
  obtain ⟨pre,v,tail,hp,he⟩ := rev_mem_split x p k w hw
  rw [hp, legs_append] at h
  have hh : R k (endAt x pre) v := h.2.1
  rw [he] at hh
  exact ⟨v,hh⟩

theorem old_source_ne_endpoint {L : Type*} (x : S) (p : List (L × S))
    (h : (x :: p.map Prod.snd).Nodup) (k : L) (w : S)
    (hw : (k,w) ∈ revFrom x p) : w ≠ endAt x p := by
  have hn := reverse_nodup h
  rw [← revFrom_vertices] at hn
  have hm : w ∈ (revFrom x p).map Prod.snd :=
    List.mem_map.mpr ⟨(k,w),hw,rfl⟩
  intro he
  exact (List.nodup_cons.mp hn).1 (he ▸ hm)

section Finite
variable [Fintype S] [DecidableEq S] [DecidableEq T]

def earlier (x : S) (p : List (Option T × S)) (t : T) : Finset S :=
  Finset.univ.filter (fun w => (some t,w) ∈ revFrom x p)

theorem mem_earlier (x : S) (p : List (Option T × S)) (t : T) (w : S) :
    w ∈ earlier x p t ↔ (some t,w) ∈ revFrom x p := by simp [earlier]

theorem earlier_card_le_one (x : S) (p : List (Option T × S)) (t : T)
    (h : (usedHubs p).Nodup) : (earlier x p t).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply hub_pair_unique (revFrom x p) t a b
  · rw [used_revFrom]
    exact reverse_nodup h
  · exact (mem_earlier x p t a).mp ha
  · exact (mem_earlier x p t b).mp hb

theorem earlier_nonempty_iff (x : S) (p : List (Option T × S)) (t : T) :
    (earlier x p t).Nonempty ↔ t ∈ usedHubs p := by
  have hu : t ∈ usedHubs (revFrom x p) ↔ t ∈ usedHubs p := by
    rw [used_revFrom]
    simp
  rw [← hu, used_mem_iff]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w, (mem_earlier x p t w).mp hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w, (mem_earlier x p t w).mpr hw⟩
end Finite
end FCSTParity
