import Mathlib.Data.List.Sublists

/-!
P113, binary specialization of indexed subword multiplicity in Zhuk,
arXiv:2612.39321v2, Appendix A.3. Candidate, not yet kernel checked.
-/
namespace P113Binary

def flip (w : List Bool) : List Bool := w.map (! ·)

@[simp] theorem flip_length (w : List Bool) : (flip w).length = w.length := by
  simp [flip]

@[simp] theorem flip_flip (w : List Bool) : flip (flip w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (!(!a)) :: flip (flip w) = a :: w
    rw [ih]
    cases a <;> rfl

@[simp] theorem flip_append (u v : List Bool) : flip (u ++ v) = flip u ++ flip v := by
  simp [flip]

/-- Number of indexed scattered occurrences, not the number of distinct subwords. -/
def occ : List Bool → List Bool → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: p, a :: w => occ (b :: p) w + if a = b then occ p w else 0
termination_by structural p w => w

@[simp] theorem occ_nil (w : List Bool) : occ [] w = 1 := by
  cases w <;> simp [occ]

theorem count_cons_map (a b : Bool) (p : List Bool) (ws : List (List Bool)) :
    (ws.map (List.cons a)).count (b :: p) =
      if a = b then ws.count p else 0 := by
  induction ws with
  | nil => simp
  | cons q ws ih =>
    cases a <;> cases b <;> simp [ih, List.count_cons]

theorem occ_native (w p : List Bool) :
    occ p w = (w.sublistsLen p.length).count p := by
  induction w generalizing p with
  | nil => cases p <;> simp [occ]
  | cons a w ih =>
    cases p with
    | nil => simp [occ]
    | cons b p =>
      simp only [occ, List.length_cons, List.sublistsLen_succ_cons, List.count_append,
        count_cons_map, ih]

@[simp] theorem occ_flip_both (p w : List Bool) :
    occ (flip p) (flip w) = occ p w := by
  induction w generalizing p with
  | nil => cases p <;> simp [flip, occ]
  | cons a w ih =>
    cases p with
    | nil => simp [flip]
    | cons b p =>
      change occ ((!b) :: flip p) ((!a) :: flip w) = occ (b :: p) (a :: w)
      have h₁ := ih (b :: p)
      change occ ((!b) :: flip p) (flip w) = occ (b :: p) w at h₁
      simp only [occ, h₁, ih]
      cases a <;> cases b <;> rfl

theorem occ_flip_word (p w : List Bool) : occ p (flip w) = occ (flip p) w := by
  simpa using occ_flip_both (flip p) w

def SymWord (k : ℕ) (w : List Bool) : Prop :=
  ∀ p : List Bool, p.length ≤ k → occ p w = occ (flip p) w

theorem sym_native_iff (k : ℕ) (w : List Bool) :
    SymWord k w ↔ ∀ p : List Bool, p.length ≤ k →
      (w.sublistsLen p.length).count p =
        ((flip w).sublistsLen p.length).count p := by
  simp only [SymWord, ← occ_native, occ_flip_word]

theorem sym_mono {k j : ℕ} {w : List Bool} (h : SymWord k w) (hj : j ≤ k) :
    SymWord j w := fun p hp => h p (hp.trans hj)

theorem sym_nil (k : ℕ) : SymWord k [] := by
  intro p hp
  cases p <;> simp [occ, flip]

/-- Sum over all words of exactly the given length; duplicates are impossible here. -/
def sumWords : ℕ → (List Bool → ℕ) → ℕ
  | 0, f => f []
  | n + 1, f => sumWords n (fun p => f (false :: p)) +
      sumWords n (fun p => f (true :: p))

theorem sumWords_zero (n : ℕ) : sumWords n (fun _ => 0) = 0 := by
  induction n <;> simp [sumWords, *]

theorem sumWords_add (n : ℕ) (f g : List Bool → ℕ) :
    sumWords n (fun p => f p + g p) = sumWords n f + sumWords n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumWords, ih]
    omega

theorem sumWords_congr (n : ℕ) (f g : List Bool → ℕ)
    (h : ∀ p, p.length = n → f p = g p) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sumWords]
    congr 1
    · apply ih; intro p hp; exact h (false :: p) (by simp [hp])
    · apply ih; intro p hp; exact h (true :: p) (by simp [hp])

theorem sumWords_flip (n : ℕ) (f : List Bool → ℕ) :
    sumWords n (fun p => f (flip p)) = sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change sumWords n (fun p => f (true :: flip p)) +
      sumWords n (fun p => f (false :: flip p)) =
      sumWords n (fun p => f (false :: p)) + sumWords n (fun p => f (true :: p))
    rw [ih (fun p => f (true :: p)), ih (fun p => f (false :: p)), Nat.add_comm]

theorem total_cons (a : Bool) (w : List Bool) (n : ℕ) :
    sumWords (n + 1) (fun p => occ p (a :: w)) =
      sumWords (n + 1) (fun p => occ p w) + sumWords n (fun p => occ p w) := by
  cases a <;> simp [sumWords, occ, sumWords_add] <;> omega

theorem total_occ (w : List Bool) (n : ℕ) :
    sumWords n (fun p => occ p w) = w.length.choose n := by
  induction w generalizing n with
  | nil =>
    cases n with
    | zero => simp [sumWords, occ]
    | succ n => simp [sumWords, occ, sumWords_zero]
  | cons a w ih =>
    cases n with
    | zero => simp [sumWords]
    | succ n =>
      rw [total_cons, ih, ih, List.length_cons, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one] <;> omega

theorem even_choose_succ {k : ℕ} {w : List Bool}
    (hw : SymWord k w) (j : ℕ) (hj : j + 1 ≤ k) :
    2 ∣ w.length.choose (j + 1) := by
  let x := sumWords j (fun p => occ (false :: p) w)
  let y := sumWords j (fun p => occ (true :: p) w)
  have hxy : x = y := calc
    x = sumWords j (fun p => occ (true :: flip p) w) := by
      apply sumWords_congr
      intro p hp
      exact hw (false :: p) (by simpa [hp] using hj)
    _ = y := sumWords_flip j (fun p => occ (true :: p) w)
  have ht : w.length.choose (j+1) = x + y := (total_occ w (j+1)).symm
  exact ⟨x, by omega⟩

end P113Binary
