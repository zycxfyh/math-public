/- STATIC, uncompiled. OPL-000180 finite-time obstruction only.
   Taati arXiv:1502.06471v2 pp.1–3 uses actual Z-indexed synchronous CA.
   Classical outward-permutivity; no priority or general density claim. -/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fin.Basic
import Init.Omega
namespace OPL180

abbrev Config := Int → Bool
abbrev LocalRule (w : Nat) := (Fin (w+1) → Bool) → Bool

/-- Consecutive offsets r-w,...,r. The rightmost input has index w. -/
def offset {w : Nat} (r : Int) (j : Fin (w+1)) : Int :=
  (j.val : Int) - (w : Int) + r

def boundary (i r : Int) (t : Nat) : Int :=
  i + (t : Int) * r

def RightPermutive {w : Nat} (f : LocalRule w) : Prop :=
  ∀ u v : Fin (w+1) → Bool,
    (∀ j, j.val < w → u j = v j) →
    u (Fin.last w) ≠ v (Fin.last w) → f u ≠ f v

/-- Literal synchronous iteration; no finite lattice or periodic wrap. -/
def run {w : Nat} (f : LocalRule w) (r : Int) : Nat → Config → Config
  | 0 => fun x => x
  | t+1 => fun x i => f (fun j => run f r t x (i + offset r j))

theorem boundary_shift {w : Nat} (i r : Int) (t : Nat) (j : Fin (w+1)) :
    boundary (i + offset r j) r t =
      boundary i r (t+1) + (j.val : Int) - (w : Int) := by
  unfold boundary offset
  rw [Nat.cast_succ, add_mul, one_mul]
  omega

theorem boundary_last (w : Nat) (i r : Int) (t : Nat) :
    boundary (i + offset r (Fin.last w)) r t = boundary i r (t+1) := by
  have h := boundary_shift i r t (Fin.last w)
  simp only [Fin.val_last] at h
  omega

/-- No coordinate larger than the terminal rightmost coordinate affects
    the time-t output, even for unrestricted rules. -/
theorem run_upper {w : Nat} (f : LocalRule w) (r : Int) (t : Nat)
    (x y : Config) (i : Int)
    (h : ∀ z ≤ boundary i r t, x z = y z) :
    run f r t x i = run f r t y i := by
  induction t generalizing i with
  | zero =>
    change x i = y i
    exact h i (by simp [boundary])
  | succ t ih =>
    change f (fun j => run f r t x (i+offset r j)) =
      f (fun j => run f r t y (i+offset r j))
    apply congrArg f
    funext j
    apply ih
    intro z hz
    apply h z
    have hs := boundary_shift i r t j
    have hj : j.val ≤ w := Nat.le_of_lt_succ j.isLt
    omega

/-- Across time the extreme coordinate remains permutive. Coordinates
    above the extreme need not agree. -/
theorem run_extreme {w : Nat} (f : LocalRule w) (hf : RightPermutive f)
    (r : Int) (t : Nat) (x y : Config) (i : Int)
    (h : ∀ z < boundary i r t, x z = y z)
    (hd : x (boundary i r t) ≠ y (boundary i r t)) :
    run f r t x i ≠ run f r t y i := by
  induction t generalizing i with
  | zero =>
    simpa [run,boundary] using hd
  | succ t ih =>
    change f (fun j => run f r t x (i+offset r j)) ≠
      f (fun j => run f r t y (i+offset r j))
    apply hf
    · intro j hj
      apply run_upper f r t x y
      intro z hz
      apply h z
      have hs := boundary_shift i r t j
      omega
    · apply ih
      · intro z hz
        apply h z
        rw [← boundary_last w i r t]
        exact hz
      · rw [boundary_last w i r t]
        exact hd

def rightCopy (w : Nat) : LocalRule w := fun u => u (Fin.last w)

theorem rightCopy_permutive (w : Nat) : RightPermutive (rightCopy w) := by
  intro u v _ h
  exact h

theorem run_rightCopy (w : Nat) (r : Int) (t : Nat) (x : Config) (i : Int) :
    run (rightCopy w) r t x i = x (boundary i r t) := by
  induction t generalizing i with
  | zero => simp [run,boundary]
  | succ t ih =>
    change run (rightCopy w) r t x (i+offset r (Fin.last w)) =
      x (boundary i r (t+1))
    rw [ih, boundary_last w i r t]

end OPL180
