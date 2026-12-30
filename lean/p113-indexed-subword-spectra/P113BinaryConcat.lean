import P113BinaryDeck

namespace P113Binary

/-- Sum of products of prefix and suffix counts over every cut of the pattern. -/
def conv (f g : List Bool → ℕ) : List Bool → ℕ
  | [] => f [] * g []
  | a :: p => f [] * g (a :: p) + conv (fun q => f (a :: q)) g p

theorem conv_zero (g : List Bool → ℕ) (p : List Bool) :
    conv (fun _ => 0) g p = 0 := by
  induction p <;> simp [conv, *]

theorem conv_add (f f' g : List Bool → ℕ) (p : List Bool) :
    conv (fun q => f q + f' q) g p = conv f g p + conv f' g p := by
  induction p generalizing f f' with
  | nil => simp [conv, Nat.add_mul]
  | cons a p ih =>
    simp only [conv, Nat.add_mul, ih]
    omega

theorem conv_congr (p : List Bool) (f f' g g' : List Bool → ℕ)
    (hf : ∀ q, q.length ≤ p.length → f q = f' q)
    (hg : ∀ q, q.length ≤ p.length → g q = g' q) :
    conv f g p = conv f' g' p := by
  induction p generalizing f f' g g' with
  | nil =>
    simp only [conv, hf [] (by simp), hg [] (by simp)]
  | cons a p ih =>
    simp only [conv, hf [] (by simp), hg (a :: p) (by rfl)]
    congr 1
    apply ih
    · intro q hq
      exact hf (a :: q) (by simpa using hq)
    · intro q hq
      apply hg q
      simp only [List.length_cons]
      omega

def prepend (a : Bool) (f : List Bool → ℕ) : List Bool → ℕ
  | [] => f []
  | b :: p => f (b :: p) + if a = b then f p else 0

theorem prepend_conv (a : Bool) (f g : List Bool → ℕ) (p : List Bool) :
    conv (prepend a f) g p = prepend a (fun q => conv f g q) p := by
  cases p with
  | nil => rfl
  | cons b p =>
    by_cases h : a = b
    · subst b
      simp only [conv, prepend, if_true, conv_add]
      omega
    · simp [conv, prepend, h]

theorem occ_cons_fun (a : Bool) (w : List Bool) :
    (fun p => occ p (a :: w)) = prepend a (fun p => occ p w) := by
  funext p
  cases p <;> simp [occ, prepend]

theorem conv_occ_nil (v p : List Bool) :
    conv (fun q => occ q []) (fun q => occ q v) p = occ p v := by
  cases p with
  | nil => simp [conv]
  | cons a p => simp [conv, occ, conv_zero]

theorem occ_append (u v p : List Bool) :
    occ p (u ++ v) = conv (fun q => occ q u) (fun q => occ q v) p := by
  induction u generalizing p with
  | nil => simpa using (conv_occ_nil v p).symm
  | cons a u ih =>
    change occ p (a :: (u ++ v)) =
      conv (fun q => occ q (a :: u)) (fun q => occ q v) p
    rw [occ_cons_fun a u]
    have he : (fun q => occ q (u ++ v)) =
        (fun q => conv (fun t => occ t u) (fun t => occ t v) q) := funext ih
    calc
      occ p (a :: (u ++ v)) = prepend a (fun q => occ q (u ++ v)) p := by
        exact congrFun (occ_cons_fun a (u ++ v)) p
      _ = prepend a (fun q => conv (fun t => occ t u) (fun t => occ t v) q) p := by rw [he]
      _ = conv (prepend a (fun q => occ q u)) (fun q => occ q v) p :=
        (prepend_conv a _ _ p).symm

theorem sym_word_deck (k : ℕ) (w : List Bool) :
    SymWord k w ↔ ∀ p : List Bool, p.length ≤ k → occ p w = occ p (flip w) := by
  simp only [SymWord, occ_flip_word]

theorem sym_append {k : ℕ} {u v : List Bool}
    (hu : SymWord k u) (hv : SymWord k v) : SymWord k (u ++ v) := by
  rw [sym_word_deck] at hu hv ⊢
  intro p hp
  rw [flip_append, occ_append, occ_append]
  apply conv_congr
  · intro q hq; exact hu q (hq.trans hp)
  · intro q hq; exact hv q (hq.trans hp)

/-- All cuts except the final cut. -/
def convProper (f g : List Bool → ℕ) : List Bool → ℕ
  | [] => 0
  | a :: p => f [] * g (a :: p) + convProper (fun q => f (a :: q)) g p

theorem conv_last (p : List Bool) (f g : List Bool → ℕ) :
    conv f g p = convProper f g p + f p * g [] := by
  induction p generalizing f with
  | nil => simp [conv, convProper]
  | cons a p ih => simp only [conv, convProper, ih]; omega

theorem convProper_congr (p : List Bool) (f f' g g' : List Bool → ℕ)
    (hf : ∀ q, q.length < p.length → f q = f' q)
    (hg : ∀ q, q.length ≤ p.length → g q = g' q) :
    convProper f g p = convProper f' g' p := by
  induction p generalizing f f' g g' with
  | nil => rfl
  | cons a p ih =>
    simp only [convProper, hf [] (by simp), hg (a :: p) (by rfl)]
    congr 1
    apply ih
    · intro q hq; exact hf (a :: q) (by simpa using hq)
    · intro q hq; apply hg q; simp only [List.length_cons]; omega

/-- The Thue–Morse doubling step raises the exact complement deck order. -/
theorem sym_double {k : ℕ} {u : List Bool} (h : SymWord k u) :
    SymWord (k + 1) (u ++ flip u) := by
  rw [sym_word_deck] at h ⊢
  intro p hp
  rw [flip_append, flip_flip, occ_append, occ_append]
  cases p with
  | nil => simp [conv]
  | cons a p =>
    simp only [conv, conv_last]
    have he :
        convProper (fun q => occ (a :: q) u) (fun q => occ q (flip u)) p =
          convProper (fun q => occ (a :: q) (flip u)) (fun q => occ q u) p := by
      apply convProper_congr
      · intro q hq; apply h; simp only [List.length_cons] at hp ⊢; omega
      · intro q hq; symm; apply h; simp only [List.length_cons] at hp; omega
    rw [he]
    simp only [occ_nil, Nat.one_mul, Nat.mul_one]
    omega

def tm : ℕ → List Bool
  | 0 => [false]
  | n + 1 => tm n ++ flip (tm n)

@[simp] theorem tm_length (n : ℕ) : (tm n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tm, ih, Nat.pow_succ, Nat.mul_two]

theorem tm_symmetric (n : ℕ) : SymWord n (tm n) := by
  induction n with
  | zero =>
    intro p hp
    cases p <;> simp_all [flip]
  | succ n ih =>
    exact sym_double ih

end P113Binary
