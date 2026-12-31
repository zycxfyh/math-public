import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace OPL163

variable {P I : Type} [DecidableEq P] [DecidableEq I]

def missing (C : Finset P) : List P → Option P
  | [] => none
  | p :: ps => if p ∈ C then missing C ps else some p

theorem missing_none (C : Finset P) (ps : List P) :
    missing C ps = none ↔ ∀ p ∈ ps, p ∈ C := by
  induction ps with
  | nil => simp [missing]
  | cons p ps ih =>
    by_cases hp : p ∈ C
    · simp [missing, hp, ih]
    · simp [missing, hp]

theorem missing_some (C : Finset P) (ps : List P) (p : P)
    (h : missing C ps = some p) : p ∉ C := by
  induction ps with
  | nil => simp [missing] at h
  | cons x xs ih =>
    by_cases hx : x ∈ C
    · exact ih (by simpa [missing, hx] using h)
    · have he : x = p := by simpa [missing, hx] using h
      exact he ▸ hx

def search (pts : List P) (ids : List I) (line : I → Finset P) :
    Nat → Finset P → List (Finset I)
  | 0, C => match missing C pts with
    | none => [∅]
    | some _ => []
  | n + 1, C => match missing C pts with
    | none => [∅]
    | some p => (ids.filter (fun i => decide (p ∈ line i ∧ Disjoint C (line i)))).flatMap
      (fun i => (search pts ids line n (C ∪ line i)).map (insert i))

theorem empty_of_covered (line : I → Finset P) (C : Finset P) (S : Finset I)
    (hne : ∀ i, (line i).Nonempty) (hC : ∀ p, p ∈ C)
    (hd : ∀ i ∈ S, Disjoint C (line i)) : S = ∅ := by
  by_contra hn
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨p, hp⟩ := hne i
  exact (Finset.disjoint_left.mp (hd i hi) (hC p) hp)

theorem search_complete (pts : List P) (ids : List I) (line : I → Finset P)
    (hpts : ∀ p, p ∈ pts) (hids : ∀ i, i ∈ ids)
    (hne : ∀ i, (line i).Nonempty)
    (fuel : Nat) (C : Finset P) (S : Finset I)
    (hs : S.card ≤ fuel)
    (hd : ∀ i ∈ S, Disjoint C (line i))
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (line i) (line j))
    (hc : ∀ p, p ∈ C ∨ ∃ i ∈ S, p ∈ line i) :
    S ∈ search pts ids line fuel C := by
  induction fuel generalizing C S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst S
    have hC : ∀ p, p ∈ C := fun p => by simpa using hc p
    have hm : missing C pts = none := (missing_none C pts).mpr (fun p _ => hC p)
    simp [search, hm]
  | succ n ih =>
    cases hm : missing C pts with
    | none =>
      have hC : ∀ p, p ∈ C := fun p => (missing_none C pts).mp hm p (hpts p)
      have he := empty_of_covered line C S hne hC hd
      subst S
      simp [search, hm]
    | some p =>
      have hpc := missing_some C pts p hm
      obtain ⟨j, hj, hpj⟩ := (hc p).resolve_left hpc
      have hjf : j ∈ ids.filter (fun i => decide (p ∈ line i ∧ Disjoint C (line i))) := by
        simp [hids j, hpj, hd j hj]
      have hsize : (S.erase j).card ≤ n := by
        rw [Finset.card_erase_of_mem hj]
        omega
      have hnewd : ∀ i ∈ S.erase j, Disjoint (C ∪ line j) (line i) := by
        intro i hi
        have hiS := (Finset.mem_erase.mp hi).2
        have hij := (Finset.mem_erase.mp hi).1
        rw [Finset.disjoint_left]
        intro q hq hqi
        rcases Finset.mem_union.mp hq with hq | hq
        · exact Finset.disjoint_left.mp (hd i hiS) hq hqi
        · exact Finset.disjoint_left.mp (hp j hj i hiS (Ne.symm hij)) hq hqi
      have hnewp : ∀ i ∈ S.erase j, ∀ l ∈ S.erase j, i ≠ l →
          Disjoint (line i) (line l) := by
        intro i hi l hl hil
        exact hp i (Finset.mem_erase.mp hi).2 l (Finset.mem_erase.mp hl).2 hil
      have hnewc : ∀ q, q ∈ C ∪ line j ∨ ∃ i ∈ S.erase j, q ∈ line i := by
        intro q
        rcases hc q with hq | ⟨i, hi, hqi⟩
        · exact Or.inl (Finset.mem_union.mpr (Or.inl hq))
        · by_cases h : i = j
          · subst i
            exact Or.inl (Finset.mem_union.mpr (Or.inr hqi))
          · exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨h, hi⟩, hqi⟩
      have hrec := ih (C ∪ line j) (S.erase j) hsize hnewd hnewp hnewc
      rw [search, hm]
      exact List.mem_flatMap.mpr ⟨j, hjf, List.mem_map.mpr
        ⟨S.erase j, hrec, Finset.insert_erase hj⟩⟩

end OPL163
