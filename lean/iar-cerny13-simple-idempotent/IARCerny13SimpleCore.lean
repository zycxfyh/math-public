/- Fixed n=13 binary automata, one cyclic permutation and a simple idempotent. UNCOMPILED. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace IARCerny13Simple
abbrev Q := ZMod 13
abbrev State := Q × Fin 14

def step (d : Q) (a : Bool) (q : Q) : Q :=
  if a then q+1 else if q=0 then d else q

def eval (d : Q) : List Bool → Q → Q
  | [], q => q
  | a::w, q => eval d w (step d a q)

def Reset (d : Q) (w : List Bool) : Prop :=
  ∃ t : Q, ∀ q, eval d w q = t

def Valid (s : State) : Prop := 0 < s.2.val
instance (s : State) : Decidable (Valid s) := by unfold Valid; infer_instance

def inInterval (d : Q) (s : State) (q : Q) : Bool :=
  (List.range s.2.val).any (fun j => s.1+d*(j : Q) == q)

-- Always a superset of the true preimage; skip a nongrowing b.
def advance (d : Q) (a : Bool) (s : State) : State :=
  if a then (s.1-1,s.2)
  else if h : s.1=d ∧ s.2.val<13 then
    (0,⟨s.2.val+1,by omega⟩)
  else s

def potential (d : Q) (s : State) : Nat :=
  if s.2.val=13 then 0
  else 13-s.2.val+(12-s.2.val)*(13-d.val)+(s.1-d).val

def formula (d : Q) : Nat := 12+11*(13-d.val)

def upperWord (d : Q) : List Bool :=
  [false] ++ (List.replicate 11 (List.replicate (13-d.val) true ++ [false])).flatten

-- All local finite obligations; no shortest-path search or trusted external computation.
def Local (d : Q) : Prop :=
  (∀ lo : Q, ∀ k : Fin 14, Valid (lo,k) → ∀ a : Bool, Valid (advance d a (lo,k))) ∧
  (∀ lo : Q, ∀ k : Fin 14, Valid (lo,k) → ∀ (a : Bool) (q : Q),
    inInterval d (lo,k) (step d a q) = true →
      inInterval d (advance d a (lo,k)) q = true) ∧
  (∀ lo : Q, ∀ k : Fin 14, Valid (lo,k) → ∀ a : Bool,
    potential d (lo,k) ≤ 1 + potential d (advance d a (lo,k))) ∧
  (∀ t q : Q, inInterval d (t,1) q=true ↔ q=t) ∧
  (∀ lo : Q, ∀ k : Fin 14, Valid (lo,k) →
    (∀ q : Q, inInterval d (lo,k) q=true) → k.val=13) ∧
  (∀ q : Q, eval d (upperWord d) q=d) ∧
  (upperWord d).length = formula d

def backState (d : Q) : List Bool → State → State
  | [], s => s
  | a::w,s => advance d a (backState d w s)

theorem back_valid {d : Q} (H : Local d) (w : List Bool) (s : State) (hs : Valid s) :
    Valid (backState d w s) := by
  induction w with
  | nil => exact hs
  | cons a w ih =>
      exact H.1 _ _ ih a

theorem back_dom {d : Q} (H : Local d) (w : List Bool) (s : State) (hs : Valid s)
    (q : Q) (h : inInterval d s (eval d w q)=true) :
    inInterval d (backState d w s) q=true := by
  induction w generalizing q with
  | nil => exact h
  | cons a w ih =>
    have hh := ih (step d a q) h
    exact H.2.1 _ _ (back_valid H w s hs) a q hh

theorem back_pot {d : Q} (H : Local d) (w : List Bool) (s : State) (hs : Valid s) :
    potential d s ≤ w.length + potential d (backState d w s) := by
  induction w with
  | nil => simp [backState]
  | cons a w ih =>
    have hh : potential d (backState d w s) ≤ 1 + potential d (advance d a (backState d w s)) :=
      H.2.2.1 _ _ (back_valid H w s hs) a
    change potential d s ≤ w.length+1 + potential d (advance d a (backState d w s))
    omega

theorem lower_of_local {d : Q} (H : Local d) (w : List Bool) (hr : Reset d w) :
    formula d ≤ w.length := by
  obtain ⟨t,ht⟩ := hr
  let s : State := (t,1)
  have hs : Valid s := by
    change 0 < (1 : Fin 14).val
    decide
  have hall : ∀ q : Q, inInterval d (backState d w s) q=true := by
    intro q
    apply back_dom H w s hs q
    rw [ht q]
    exact (H.2.2.2.1 t t).mpr rfl
  have hk := H.2.2.2.2.1 _ _ (back_valid H w s hs) hall
  have hz : potential d (backState d w s)=0 := by simp [potential,hk]
  have hp := back_pot H w s hs
  rw [hz,Nat.add_zero] at hp
  have hmin : formula d ≤ potential d s := by simp [formula,potential,s]
  exact hmin.trans hp

theorem exact_of_local {d : Q} (H : Local d) :
    (∃ w : List Bool, Reset d w ∧ w.length=formula d) ∧
    (∀ w : List Bool, Reset d w → formula d ≤ w.length) :=
  ⟨⟨upperWord d,⟨d,H.2.2.2.2.2.1⟩,H.2.2.2.2.2.2⟩,lower_of_local H⟩

theorem step_zero_false (q : Q) : step 0 false q = q := by
  by_cases h : q=0 <;> simp [step,h]
theorem step_zero_inj (a : Bool) : Function.Injective (step 0 a) := by
  intro x y h
  cases a
  · simpa only [step_zero_false] using h
  · exact add_right_cancel (show x+1=y+1 from h)
theorem eval_zero_inj (w : List Bool) : Function.Injective (eval 0 w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons a w ih => intro x y h; exact step_zero_inj a (ih h)
theorem zero_not_reset (w : List Bool) : ¬ Reset 0 w := by
  rintro ⟨t,h⟩
  have bad : (0:Q)=1 := eval_zero_inj w ((h 0).trans (h 1).symm)
  exact (show (0 : Q) ≠ 1 by decide) bad

end IARCerny13Simple
