import Mathlib.Data.List.Sublists

/-! Fixed ternary word bridge for the original Zhuk A.10 support observation.
Paper candidate; not yet kernel checked. -/
namespace P113Ternary

inductive Letter
  | x | y | o
  deriving DecidableEq

def swap : Letter → Letter
  | .x => .y
  | .y => .x
  | .o => .o

def flip (p : List Letter) := p.map swap

@[simp] theorem flip_length (p : List Letter) : (flip p).length = p.length := by
  simp [flip]

@[simp] theorem flip_append (p q : List Letter) : flip (p ++ q) = flip p ++ flip q := by
  simp [flip]

def occ : List Letter → List Letter → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | b :: p, a :: w => occ (b :: p) w + if a = b then occ p w else 0
termination_by structural p w => w

@[simp] theorem occ_nil (w : List Letter) : occ [] w = 1 := by
  cases w <;> simp [occ]

theorem count_cons_map (a b : Letter) (p : List Letter) (ws : List (List Letter)) :
    (ws.map (List.cons a)).count (b :: p) =
      if a = b then ws.count p else 0 := by
  induction ws with
  | nil => simp
  | cons q ws ih => cases a <;> cases b <;> simp [ih,List.count_cons]

theorem occ_native (w p : List Letter) :
    occ p w = (w.sublistsLen p.length).count p := by
  induction w generalizing p with
  | nil => cases p <;> simp [occ]
  | cons a w ih =>
    cases p with
    | nil => simp [occ]
    | cons b p =>
      simp only [occ, List.length_cons, List.sublistsLen_succ_cons, List.count_append,
        count_cons_map, ih]

@[simp] theorem swap_swap (a : Letter) : swap (swap a) = a := by cases a <;> rfl

@[simp] theorem flip_flip (p : List Letter) : flip (flip p) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change swap (swap a) :: flip (flip p) = a :: p
    rw [ih,swap_swap]

@[simp] theorem occ_flip_both (p w : List Letter) :
    occ (flip p) (flip w) = occ p w := by
  induction w generalizing p with
  | nil => cases p <;> simp [flip,occ]
  | cons a w ih =>
    cases p with
    | nil => simp [flip]
    | cons b p =>
      change occ (swap b :: flip p) (swap a :: flip w) = occ (b :: p) (a :: w)
      have h₁ := ih (b :: p)
      change occ (swap b :: flip p) (flip w) = occ (b :: p) w at h₁
      simp only [occ,h₁,ih]
      cases a <;> cases b <;> rfl

theorem occ_flip_word (p w : List Letter) : occ p (flip w) = occ (flip p) w := by
  simpa using occ_flip_both (flip p) w

def Sym (k : ℕ) (w : List Letter) : Prop :=
  ∀ p : List Letter, p.length ≤ k → occ p w = occ (flip p) w

theorem sym_native_iff (k : ℕ) (w : List Letter) :
    Sym k w ↔ ∀ p : List Letter, p.length ≤ k →
      (w.sublistsLen p.length).count p =
        ((flip w).sublistsLen p.length).count p := by
  simp only [Sym,←occ_native,occ_flip_word]

theorem sym_prepend_o {k : ℕ} {w : List Letter} (h : Sym k w) : Sym k (.o :: w) := by
  intro p hp
  cases p with
  | nil => simp [flip]
  | cons b p =>
    have h₁ := h (b :: p) hp
    have h₂ := h p (by simp only [List.length_cons] at hp; omega)
    change occ (b :: p) (.o :: w) = occ (swap b :: flip p) (.o :: w)
    change occ (b :: p) w = occ (swap b :: flip p) w at h₁
    simp only [occ,←h₁,←h₂]
    cases b <;> rfl

/-- Last-position split, rather than a second general convolution construction. -/
theorem occ_snoc (q w : List Letter) (b a : Letter) :
    occ (q ++ [b]) (w ++ [a]) = occ (q ++ [b]) w + if a = b then occ q w else 0 := by
  induction w generalizing q with
  | nil =>
    cases q with
    | nil => simp [occ]
    | cons c q => cases q <;> simp [occ]
  | cons c w ih =>
    cases q with
    | nil =>
      simp only [List.nil_append,List.cons_append,occ,occ_nil]
      have hh := ih []
      simp only [List.nil_append,occ_nil] at hh
      rw [hh]
      by_cases h : a = b <;> by_cases h' : c = b <;> simp [h,h'] <;> omega
    | cons d q =>
      simp only [List.cons_append,occ]
      have h₁ := ih (d :: q)
      have h₂ := ih q
      simp only [List.cons_append] at h₁
      rw [h₁,h₂]
      by_cases h : a = b <;> by_cases h' : c = d <;> simp [h,h'] <;> omega

theorem sym_append_o {k : ℕ} {w : List Letter} (h : Sym k w) : Sym k (w ++ [.o]) := by
  intro p hp
  induction p using List.reverseRecOn with
  | nil => simp [flip]
  | append_singleton q b _ =>
    have h₁ := h (q ++ [b]) hp
    have h₂ := h q (by simp at hp; omega)
    change occ (q ++ [b]) (w ++ [.o]) = occ (flip (q ++ [b])) (w ++ [.o])
    rw [flip_append,occ_snoc]
    change occ (q ++ [b]) w + (if Letter.o = b then occ q w else 0) =
      occ (flip q ++ [swap b]) (w ++ [.o])
    rw [occ_snoc]
    rw [show occ (q ++ [b]) w = occ (flip q ++ [swap b]) w by simpa [flip] using h₁,h₂]
    cases b <;> rfl

def padLeft : ℕ → List Letter → List Letter
  | 0,w => w
  | n+1,w => .o :: padLeft n w

def padRight : ℕ → List Letter → List Letter
  | 0,w => w
  | n+1,w => padRight n w ++ [.o]

@[simp] theorem padLeft_length (n : ℕ) (w : List Letter) :
    (padLeft n w).length = n+w.length := by
  induction n <;> simp [padLeft, *] <;> omega

@[simp] theorem padRight_length (n : ℕ) (w : List Letter) :
    (padRight n w).length = w.length+n := by
  induction n <;> simp [padRight, *] <;> omega

theorem sym_padLeft {k : ℕ} {w : List Letter} (h : Sym k w) (n : ℕ) :
    Sym k (padLeft n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact sym_prepend_o ih

theorem sym_padRight {k : ℕ} {w : List Letter} (h : Sym k w) (n : ℕ) :
    Sym k (padRight n w) := by
  induction n with
  | zero => exact h
  | succ n ih => exact sym_append_o ih

open Letter

def w8 : List Letter := [x,y,y,x,y,x,x,y]
def w12 : List Letter := [y,x,y,x,x,x,y,y,y,x,y,x]
def t10 : List Letter := [x,y,o,y,x,y,x,o,x,y]
def t15 : List Letter := [y,x,y,o,x,x,x,o,y,y,y,o,x,y,x]

theorem sym_from_small_checks (w : List Letter)
    (h₁ : ∀ a, occ [a] w = occ (flip [a]) w)
    (h₂ : ∀ a b, occ [a,b] w = occ (flip [a,b]) w)
    (h₃ : ∀ a b c, occ [a,b,c] w = occ (flip [a,b,c]) w) : Sym 3 w := by
  intro p hp
  cases p with
  | nil => simp [flip]
  | cons a p =>
    cases p with
    | nil => exact h₁ a
    | cons b p =>
      cases p with
      | nil => exact h₂ a b
      | cons c p =>
        cases p with
        | nil => exact h₃ a b c
        | cons d p => simp only [List.length_cons] at hp; omega

theorem w8_sym : Sym 3 w8 := by
  apply sym_from_small_checks
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide
  · intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem w12_sym : Sym 3 w12 := by
  apply sym_from_small_checks
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide
  · intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem t10_sym : Sym 3 t10 := by
  apply sym_from_small_checks
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide
  · intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem t15_sym : Sym 3 t15 := by
  apply sym_from_small_checks
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide
  · intro a b c; cases a <;> cases b <;> cases c <;> decide

end P113Ternary
