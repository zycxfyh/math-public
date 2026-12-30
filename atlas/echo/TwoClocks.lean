/-
Two clocks, one walk. A standalone companion to the reader's experiment.
Tested with the same Lean 4.35.0 as the degree-four examples. No Mathlib.

`walks a k z` counts words of length k that take z to residue 0 (mod 21),
with four letters +1, -1, +a, -a. This file proves a statement about that
recurrence. The paper's SimpleGraph theorem is in a separate proof packet.
-/
import Init

namespace TwoClocks

def walks (a : Int) : Nat → Int → Int
  | 0, z => if z % 21 = 0 then 1 else 0
  | k + 1, z =>
    walks a k (z + 1) + walks a k (z - 1) +
    walks a k (z + a) + walks a k (z - a)

private def tick (q : Int) : Int := if q % 3 = 0 then 1 else 0

private theorem cycle (q : Int) : tick (q + 1) + tick (q - 1) = 1 - tick q := by
  unfold tick
  split <;> split <;> split <;> omega

-- Difference of B and A at time zero, in the coordinates of the two tapes.
private def gate (p q : Int) : Int :=
  if p % 7 = 0 then tick q - tick (p + q) else 0

private theorem mirror (p q : Int) :
    gate p (q + 1) + gate p (q - 1) = -gate p q := by
  unfold gate
  by_cases h : p % 7 = 0
  · simp only [h, ite_true, ← Int.add_assoc, ← Int.add_sub_assoc]
    have := cycle q
    have := cycle (p + q)
    omega
  · simp [h]

-- Sum over the first tape only. Each step on the second tape negates the gate.
private def tape : Nat → Int → Int → Int
  | 0, p, q => gate p q
  | k + 1, p, q => tape k (p + 1) q + tape k (p - 1) q

private theorem reflect (k : Nat) (p q : Int) :
    tape k p (q + 1) + tape k p (q - 1) = -tape k p q := by
  induction k generalizing p with
  | zero => exact mirror p q
  | succ k ih =>
    simp only [tape]
    have := ih (p + 1)
    have := ih (p - 1)
    omega

-- The sign pairs (++), (--), (-+), (+-) correspond to (+1,-1,+6,-6)
-- in A. In B the last two letters are interchanged and have magnitude 8.
private theorem unfoldWalk (k : Nat) (p q z w : Int)
    (ha : 2 * z = -5 * p + 7 * q) (hb : 2 * w = 9 * p - 7 * q) :
    walks 6 k z - walks 8 k w =
      if k % 2 = 0 then -tape k p q else tape k p q := by
  induction k generalizing p q z w with
  | zero =>
    simp only [walks, tape, gate, tick, Nat.zero_mod, ite_true]
    split <;> split <;> split
    all_goals repeat' first | split
    all_goals omega
  | succ k ih =>
    have h₁ := ih (p + 1) (q + 1) (z + 1) (w + 1) (by omega) (by omega)
    have h₂ := ih (p - 1) (q - 1) (z - 1) (w - 1) (by omega) (by omega)
    have h₃ := ih (p - 1) (q + 1) (z + 6) (w - 8) (by omega) (by omega)
    have h₄ := ih (p + 1) (q - 1) (z - 6) (w + 8) (by omega) (by omega)
    have h₅ := reflect k (p + 1) q
    have h₆ := reflect k (p - 1) q
    simp only [walks, tape]
    by_cases h : k % 2 = 0
    · simp only [h, ite_true] at h₁ h₂ h₃ h₄
      split <;> omega
    · simp only [h, ite_false] at h₁ h₂ h₃ h₄
      split <;> omega

/-- Number of sign strings whose final sum, starting at p, is divisible
by seven but not by three. Repeated vertices are allowed. -/
def extra : Nat → Int → Int
  | 0, p => if p % 7 = 0 ∧ p % 3 ≠ 0 then 1 else 0
  | k + 1, p => extra k (p + 1) + extra k (p - 1)

private theorem tape_zero (k : Nat) (p : Int) : tape k p 0 = extra k p := by
  induction k generalizing p with
  | zero =>
    simp only [tape, gate, tick, extra, Int.add_zero]
    split <;> repeat' first | split
    all_goals omega
  | succ k ih => simp only [tape, extra, ih]

/-- The entire gap is a signed count of *one* binary tape. -/
theorem gap (k : Nat) : walks 6 k 0 - walks 8 k 0 =
    if k % 2 = 0 then -extra k 0 else extra k 0 := by
  simpa only [tape_zero] using unfoldWalk k 0 0 0 0 (by decide) (by decide)

private theorem nonnegative (k : Nat) (p : Int) : 0 ≤ extra k p := by
  induction k generalizing p with
  | zero => unfold extra; split <;> decide
  | succ k ih => exact Int.add_nonneg (ih _) (ih _)

private theorem reachable (k : Nat) (p : Int) :
    0 < extra k p ↔ ∃ d : Int, d % 7 = 0 ∧ d % 3 ≠ 0 ∧
      p - k ≤ d ∧ d ≤ p + k ∧ (d - p - k) % 2 = 0 := by
  induction k generalizing p with
  | zero =>
    unfold extra
    constructor
    · intro h
      refine ⟨p, ?_⟩
      split at h <;> omega
    · rintro ⟨d, hd⟩
      split <;> omega
  | succ k ih =>
    rw [extra]
    have pos : 0 < extra k (p+1) + extra k (p-1) ↔
        0 < extra k (p+1) ∨ 0 < extra k (p-1) := by
      have := nonnegative k (p+1)
      have := nonnegative k (p-1)
      omega
    rw [pos, ih, ih]
    constructor
    · rintro (⟨d, hd⟩ | ⟨d, hd⟩) <;> exact ⟨d, by omega⟩
    · rintro ⟨d, hd⟩
      by_cases h : p + 1 - k ≤ d
      · exact Or.inl ⟨d, by omega⟩
      · exact Or.inr ⟨d, by omega⟩

theorem first_returns (k : Nat) : 0 < extra k 0 ↔
    (k % 2 = 1 ∧ 7 ≤ k) ∨ (k % 2 = 0 ∧ 14 ≤ k) := by
  rw [reachable]
  constructor
  · rintro ⟨d, h₇, h₃, lo, hi, parity⟩
    have hn : d ≠ 0 := by omega
    omega
  · rintro (ho | he)
    · exact ⟨7, by omega⟩
    · exact ⟨14, by omega⟩

/-- Exactly when each graph has more returns, including k = 0. -/
theorem comparison (k : Nat) :
    (walks 6 k 0 > walks 8 k 0 ↔ k % 2 = 1 ∧ 7 ≤ k) ∧
    (walks 6 k 0 < walks 8 k 0 ↔ k % 2 = 0 ∧ 14 ≤ k) := by
  have h := gap k
  have := nonnegative k 0
  have := first_returns k
  split at h <;> omega

/- A second, visual argument. At the first visit to the unused residue,
negate the rest of the second row. This is the fold in the interactive plot. -/
namespace Fold

abbrev Row := List Bool

def step (b : Bool) : Int := if b then 1 else -1

def finish : Int → Row → Int
  | x, [] => x
  | x, b :: r => finish (x + step b) r

def hits (p : Int) : Int → Row → Prop
  | x, [] => x % 3 = p % 3
  | x, b :: r => x % 3 = p % 3 ∨ hits p (x + step b) r

def flip (p : Int) : Int → Row → Row
  | _, [] => []
  | x, b :: r =>
    if x % 3 = p % 3 then (!b) :: r.map Bool.not
    else b :: flip p (x + step b) r

theorem length (p x : Int) (r : Row) : (flip p x r).length = r.length := by
  induction r generalizing x with
  | nil => rfl
  | cons b r ih => simp [flip, apply_ite List.length, ih]

theorem involution (p x : Int) (r : Row) : flip p x (flip p x r) = r := by
  induction r generalizing x with
  | nil => rfl
  | cons b r ih =>
    by_cases h : x % 3 = p % 3
    · simp [flip, h, List.map_map, Function.comp_def]
    · simp [flip, h, ih]

private theorem reversed (x y : Int) (r : Row) :
    finish x (r.map Bool.not) + finish y r = x + y := by
  induction r generalizing x y with
  | nil => rfl
  | cons b r ih =>
    simp only [List.map_cons, finish]
    rw [ih]
    cases b <;> simp [step] <;> omega

private theorem reflected (p x : Int) (r : Row) (h : hits p x r) :
    (finish x (flip p x r) + finish x r) % 3 = (2 * p) % 3 := by
  induction r generalizing x with
  | nil =>
    simp only [hits] at h
    simp only [flip, finish]
    omega
  | cons b r ih =>
    rw [hits] at h
    rw [flip]
    split
    · change (finish x ((b :: r).map Bool.not) + finish x (b :: r)) % 3 = _
      rw [reversed]
      omega
    · exact ih _ (h.resolve_left (by assumption))

/-- After a hit, exchanging rows swaps the two tests for returning. -/
theorem swap (p : Int) (r : Row) (h : hits p 0 r) :
    ((p + finish 0 r) % 3 = 0 ↔ finish 0 (flip p 0 r) % 3 = 0) ∧
    (finish 0 r % 3 = 0 ↔ (p + finish 0 (flip p 0 r)) % 3 = 0) := by
  have := reflected p 0 r h
  omega

private theorem away (p x : Int) (r : Row) (h : ¬hits p x r) : x % 3 ≠ p % 3 := by
  cases r with
  | nil => exact h
  | cons b r => exact fun e => h (Or.inl e)

/-- At a fixed length there is at most one path avoiding the third residue. -/
theorem unique (p x : Int) (r s : Row) (hr : ¬hits p x r) (hs : ¬hits p x s)
    (len : r.length = s.length) : r = s := by
  induction r generalizing x s with
  | nil => cases s <;> simp_all
  | cons b r ih =>
    cases s with
    | nil => simp at len
    | cons c s =>
      have h := away p x _ hr
      have u : ¬hits p (x + step b) r := fun e => hr (Or.inr e)
      have v : ¬hits p (x + step c) s := fun e => hs (Or.inr e)
      have eq : b = c := by
        have := away p _ r u
        have := away p _ s v
        cases b <;> cases c <;> simp [step] at * <;> omega
      subst c
      rw [ih _ _ u v (by simpa using len)]

/-- A first encounter remains an encounter after the fold. -/
theorem still_hits (p x : Int) (r : Row) (h : hits p x r) : hits p x (flip p x r) := by
  induction r generalizing x with
  | nil => exact h
  | cons b r ih =>
    rw [hits] at h
    rw [flip]
    split
    · exact Or.inl (by assumption)
    · exact Or.inr (ih _ (h.resolve_left (by assumption)))

/-- At any allowed starting height, an avoiding row exists for every length. -/
theorem exists_row (p x : Int) (n : Nat) (hx : x % 3 ≠ p % 3) :
    ∃ r : Row, r.length = n ∧ ¬hits p x r := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, hx⟩
  | succ n ih =>
    have next : ∃ b : Bool, (x + step b) % 3 ≠ p % 3 := by
      by_cases h : (x + 1) % 3 = p % 3
      · exact ⟨false, by simp [step]; omega⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb⟩ := next
    obtain ⟨r, hr, hn⟩ := ih _ hb
    exact ⟨b :: r, by simp [hr], fun h => hn (h.resolve_left hx)⟩

private theorem avoid_end (p x : Int) (r : Row) (h : ¬hits p x r) :
    if r.length % 2 = 0 then finish x r % 3 = x % 3
    else (finish x r + x + p) % 3 = 0 := by
  induction r generalizing x with
  | nil => simp [finish]
  | cons b r ih =>
    have hx := away p x _ h
    have y : ¬hits p (x + step b) r := fun e => h (Or.inr e)
    have hy := away p _ _ y
    have link : (x + step b + x + p) % 3 = 0 := by
      have tx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have tp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases tx with h₁|h₁|h₁ <;> rcases tp with h₂|h₂|h₂ <;>
        cases b <;> simp [step] at hy ⊢ <;> omega
    have := ih _ y
    simp only [List.length_cons, finish]
    split at this <;> split <;> omega

theorem survivor (p : Int) (r : Row) (h : ¬hits p 0 r) :
    (r.length % 2 = 0 ∧ finish 0 r % 3 = 0) ∨
    (r.length % 2 = 1 ∧ (p + finish 0 r) % 3 = 0) := by
  have := avoid_end p 0 r h
  split at this <;> omega

end Fold

end TwoClocks
