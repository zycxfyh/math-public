/- A sink-chain extension of the verified DeVos six-vertex witness.
   No new finite enumeration. Target Lean 4.35 / Mathlib 56a0058.
   UNCOMPILED. -/
import FCDeVosOriginal
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Max

namespace FCDeVos.SinkChain
open Finset

abbrev W (k : ℕ) := V ⊕ Fin k

def adj {k : ℕ} : W k → W k → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a < b

def joinG (k : ℕ) : Digraph (W k) := ⟨adj⟩

def joinCol {k : ℕ} : W k → W k → C
  | .inl a, .inl b => col a b
  | _, _ => 0

theorem join_tournament (k : ℕ) : IsTournament (joinG k) := by
  constructor
  · intro v
    cases v with
    | inl a => exact tournament.1 a
    | inr a => exact lt_irrefl a
  · intro u v hn
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        exact tournament.2 a b (fun h => hn (congrArg Sum.inl h))
      | inr b => simp [joinG, adj]
    | inr a =>
      cases v with
      | inl b => simp [joinG, adj]
      | inr b =>
        change a < b ↔ ¬ b < a
        have hne : a ≠ b := fun h => hn (congrArg Sum.inr h)
        exact ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (le_of_not_gt h) hne⟩

theorem join_all_colours (k : ℕ) :
    ∀ c : C, ∃ a b : W k, (joinG k).Adj a b ∧ joinCol a b = c := by
  intro c
  obtain ⟨a,b,ha,hb⟩ := uses_every_colour c
  exact ⟨.inl a,.inl b,ha,hb⟩

def rank {k : ℕ} : W k → ℕ
  | .inl _ => 0
  | .inr b => b.val + 1

theorem rank_strict_from_new {k : ℕ} {a b : W k}
    (h : (joinG k).Adj a b) (ha : 0 < rank a) : rank a < rank b := by
  cases a with
  | inl a => exact False.elim (Nat.not_lt_zero _ ha)
  | inr a =>
    cases b with
    | inl b => exact False.elim h
    | inr b =>
      change a.val < b.val at h
      change a.val + 1 < b.val + 1
      omega

theorem cycle_rank_zero {k n : ℕ} (p : Fin (n+3) → W k)
    (he : ∀ i, (joinG k).Adj (p i) (p (i+1))) :
    ∀ i, rank (p i) = 0 := by
  obtain ⟨j,_,hj⟩ := exists_max_image
    (univ : Finset (Fin (n+3))) (fun i => rank (p i)) ⟨0,mem_univ _⟩
  have h0 : rank (p j) = 0 := by
    by_contra h
    have hp : 0 < rank (p j) := Nat.pos_of_ne_zero h
    have hs := rank_strict_from_new (he j) hp
    exact (Nat.not_lt_of_ge (hj (j+1) (mem_univ _))) hs
  intro i
  have hi := hj i (mem_univ _)
  rw [h0] at hi
  omega

def oldProj {k : ℕ} : W k → V
  | .inl a => a
  | .inr _ => 0

theorem old_of_rank_zero {k : ℕ} (a : W k) (h : rank a = 0) :
    a = .inl (oldProj a) := by
  cases a with
  | inl a => rfl
  | inr a => simp [rank] at h

theorem join_no_cycle (k : ℕ) : ¬ HasRainbowCycle (joinG k) joinCol := by
  rintro ⟨n,p,hp,he,hc⟩
  have hold : ∀ i, p i = .inl (oldProj (p i)) :=
    fun i => old_of_rank_zero _ (cycle_rank_zero p he i)
  let q : Fin (n+3) → V := fun i => oldProj (p i)
  have hq : ∀ i, p i = .inl (q i) := hold
  have hqinj : Function.Injective q := by
    intro a b hab
    apply hp
    rw [hq a,hq b,hab]
  have hqe : ∀ i, G.Adj (q i) (q (i+1)) := by
    intro i
    have h := he i
    rw [hq i,hq (i+1)] at h
    exact h
  have hqc : Function.Injective (fun i => col (q i) (q (i+1))) := by
    intro a b hab
    apply hc
    change joinCol (p a) (p (a+1)) = joinCol (p b) (p (b+1))
    rw [hq a,hq (a+1),hq b,hq (b+1)]
    exact hab
  exact no_rainbow_cycle ⟨n,q,hqinj,hqe,hqc⟩

def oldMask {k : ℕ} (v : V) (i : C) : W k → Prop
  | .inl w => (reach v i).testBit w.val = true
  | .inr _ => True

theorem oldMask_closed {k : ℕ} (v : V) (i : C) {a b : W k}
    (hm : oldMask v i a) (h : (joinG k).Adj a b ∧ joinCol a b = i) :
    oldMask v i b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact reach_closed v i a b hm h.1 h.2
    | inr b => trivial
  | inr a =>
    cases b with
    | inl b => exact False.elim h.1
    | inr b => trivial

theorem old_mask_sound {k : ℕ} (v : V) (i : C) (w : W k)
    (h : Relation.ReflTransGen (fun a b => (joinG k).Adj a b ∧ joinCol a b = i)
      (.inl v) w) : oldMask v i w := by
  induction h with
  | refl => exact reach_self v i
  | tail _ hab ih => exact oldMask_closed v i ih hab

theorem old_cannot_reach_pred {k : ℕ} (v : V) :
    ¬ MonoReachable (joinG k) joinCol (.inl v) (.inl (v-1)) := by
  rintro ⟨i,h⟩
  have hm := old_mask_sound v i _ h
  change (reach v i).testBit (v-1).val = true at hm
  rw [reach_misses_pred v i] at hm
  cases hm

def isNew {k : ℕ} : W k → Prop
  | .inl _ => False
  | .inr _ => True

theorem new_closed {k : ℕ} {a b : W k} (ha : isNew a)
    (h : (joinG k).Adj a b) : isNew b := by
  cases a with
  | inl a => exact False.elim ha
  | inr a =>
    cases b with
    | inl b => exact False.elim h
    | inr b => trivial

theorem new_mask_sound {k : ℕ} (a : Fin k) (i : C) (w : W k)
    (h : Relation.ReflTransGen (fun u v => (joinG k).Adj u v ∧ joinCol u v = i)
      (.inr a) w) : isNew w := by
  induction h with
  | refl => trivial
  | tail _ hab ih => exact new_closed ih hab.1

theorem new_cannot_reach_old {k : ℕ} (a : Fin k) (b : V) :
    ¬ MonoReachable (joinG k) joinCol (.inr a) (.inl b) := by
  rintro ⟨i,h⟩
  exact new_mask_sound a i _ h

theorem join_no_monosource (k : ℕ) :
    ¬ ∃ v : W k, ∀ w, MonoReachable (joinG k) joinCol v w := by
  rintro ⟨v,h⟩
  cases v with
  | inl a => exact old_cannot_reach_pred a (h (.inl (a-1)))
  | inr a => exact new_cannot_reach_old a 0 (h (.inl 0))

theorem card_witness (k : ℕ) : Fintype.card (W k) = 6+k := by
  simp [W]

theorem extension (k : ℕ) :
    ∃ (T : Digraph (W k)) (c : W k → W k → C),
      IsTournament T ∧ ¬ HasRainbowCycle T c ∧
      (∀ i, ∃ a b, T.Adj a b ∧ c a b = i) ∧
      ¬ (∃ v, ∀ w, MonoReachable T c v w) :=
  ⟨joinG k,joinCol,join_tournament k,join_no_cycle k,
    join_all_colours k,join_no_monosource k⟩

theorem counterexample_at_order (n : ℕ) (hn : 6 ≤ n) :
    Fintype.card (W (n-6)) = n ∧
    ∃ (T : Digraph (W (n-6))) (c : W (n-6) → W (n-6) → C),
      IsTournament T ∧ ¬ HasRainbowCycle T c ∧
      (∀ i, ∃ a b, T.Adj a b ∧ c a b = i) ∧
      ¬ (∃ v, ∀ w, MonoReachable T c v w) := by
  refine ⟨?_, extension (n-6)⟩
  rw [card_witness]
  omega

end FCDeVos.SinkChain
