import P113TernaryDeck

namespace P113Ternary

/-- Interval sum of signed integer coefficient representatives. -/
def block (f : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f i + block f (i+1) n

def occupiedSum (f : ℕ → ℤ) (i : ℕ) : List Letter → ℤ
  | [] => 0
  | a::w => (if a = .o then 0 else f i) + occupiedSum f (i+1) w

def Observes (r : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ w : List Letter, w.length = r → Sym 3 w → occupiedSum f 0 w % 8 = 0

theorem block_last (f : ℕ → ℤ) (i n : ℕ) :
    block f i (n+1) = block f i n + f (i+n) := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    change f i + block f (i+1) (n+1) =
      (f i + block f (i+1) n) + f (i+(n+1))
    rw [ih, show i+1+n=i+(n+1) by omega]
    omega

theorem block_add (f : ℕ → ℤ) (i n m : ℕ) :
    block f i (n+m) = block f i n + block f (i+n) m := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.succ_add]
    change f i + block f (i+1) (n+m) =
      (f i + block f (i+1) n) + block f (i+(n+1)) m
    rw [ih,show i+1+n=i+(n+1) by omega]
    omega

theorem occupied_append (f : ℕ → ℤ) (i : ℕ) (u v : List Letter) :
    occupiedSum f i (u++v) = occupiedSum f i u + occupiedSum f (i+u.length) v := by
  induction u generalizing i with
  | nil => simp [occupiedSum]
  | cons a u ih =>
    change (if a=Letter.o then 0 else f i) + occupiedSum f (i+1) (u++v) =
      ((if a=Letter.o then 0 else f i) + occupiedSum f (i+1) u) +
        occupiedSum f (i+(u.length+1)) v
    rw [ih,show i+1+u.length=i+(u.length+1) by omega]
    omega

theorem occupied_padLeft (f : ℕ → ℤ) (i n : ℕ) (w : List Letter) :
    occupiedSum f i (padLeft n w) = occupiedSum f (i+n) w := by
  induction n generalizing i with
  | zero => simp [padLeft]
  | succ n ih =>
    simp [padLeft,occupiedSum]
    rw [ih,show i+1+n=i+(n+1) by omega]

theorem occupied_padRight (f : ℕ → ℤ) (i n : ℕ) (w : List Letter) :
    occupiedSum f i (padRight n w) = occupiedSum f i w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padRight,occupied_append,ih]
    simp [occupiedSum]

theorem observed_window {r : ℕ} {f : ℕ → ℤ} (hf : Observes r f)
    {w : List Letter} (hw : Sym 3 w) (i : ℕ) (hi : i+w.length ≤ r) :
    occupiedSum f i w % 8 = 0 := by
  let v := padRight (r-(i+w.length)) (padLeft i w)
  have hv : v.length = r := by
    dsimp [v]; simp <;> omega
  have hs : Sym 3 v := sym_padRight (sym_padLeft hw i) _
  have h := hf v hv hs
  dsimp [v] at h
  rw [occupied_padRight,occupied_padLeft] at h
  simpa only [Nat.zero_add] using h

def t10Support (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  f i+f (i+1)+f (i+3)+f (i+4)+f (i+5)+f (i+6)+f (i+8)+f (i+9)

def t15Support (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  f i+f (i+1)+f (i+2)+f (i+4)+f (i+5)+f (i+6)+
    f (i+8)+f (i+9)+f (i+10)+f (i+12)+f (i+13)+f (i+14)

theorem observed_blocks {r : ℕ} {f : ℕ → ℤ} (hf : Observes r f) :
    (∀ i, i+8 ≤ r → block f i 8%8=0) ∧
    (∀ i, i+12 ≤ r → block f i 12%8=0) ∧
    (∀ i, i+10 ≤ r → t10Support f i%8=0) ∧
    (∀ i, i+15 ≤ r → t15Support f i%8=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have h := observed_window hf w8_sym i (by simpa [w8] using hi)
    simpa [w8,occupiedSum,block] using h
  · intro i hi
    have h := observed_window hf w12_sym i (by simpa [w12] using hi)
    simpa [w12,occupiedSum,block] using h
  · intro i hi
    have h := observed_window hf t10_sym i (by simpa [t10] using hi)
    simp [t10,occupiedSum,Nat.add_assoc] at h
    unfold t10Support
    omega
  · intro i hi
    have h := observed_window hf t15_sym i (by simpa [t15] using hi)
    simp [t15,occupiedSum,Nat.add_assoc] at h
    unfold t15Support
    omega

def Period (f : ℕ → ℤ) (p r : ℕ) : Prop :=
  ∀ i, i+p < r → f (i+p) = f i

theorem window_period (f : ℕ → ℤ) (p r : ℕ)
    (hn : ∀ i, i < r → 0 ≤ f i ∧ f i < 8)
    (hw : ∀ i, i+p ≤ r → block f i p%8=0) : Period f p r := by
  intro i hi
  have h₁ := hw i (by omega)
  have h₂ := hw (i+1) (by omega)
  have h₃ := block_last f i p
  change f i+block f (i+1) p=block f i p+f (i+p) at h₃
  have h₄ := hn i (by omega)
  have h₅ := hn (i+p) hi
  omega

theorem four_period {f : ℕ → ℤ} {r : ℕ} (hr : 16 ≤ r)
    (h8 : Period f 8 r) (h12 : Period f 12 r) : Period f 4 r := by
  intro i hi
  by_cases h₁ : i+12 < r
  · have h := h8 (i+4) (by omega)
    rw [show i+4+8=i+12 by omega] at h
    exact h.symm.trans (h12 i h₁)
  · by_cases h₂ : 8 ≤ i
    · have h := h8 (i-8) (by omega)
      have h' := h12 (i-8) (by omega)
      rw [show i-8+8=i by omega] at h
      rw [show i-8+12=i+4 by omega] at h'
      exact h'.trans h.symm
    · have h := h8 i (by omega)
      have h' := h12 (i-4) (by omega)
      have h'' := h8 (i-4) (by omega)
      rw [show i-4+12=i+8 by omega] at h'
      rw [show i-4+8=i+4 by omega] at h''
      exact h''.trans (h'.symm.trans h)

theorem block_period {f : ℕ → ℤ} {p r : ℕ} (hp : Period f p r)
    (i n : ℕ) (hi : i+p+n ≤ r) :
    block f (i+p) n = block f i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change f (i+p)+block f (i+p+1) n = f i+block f (i+1) n
    rw [hp i (by omega),show i+p+1=i+1+p by omega,ih (i+1) (by omega)]

theorem four_block_zero {f : ℕ → ℤ} {r : ℕ} (hp : Period f 4 r)
    (h0 : block f 0 4%8=0) (i : ℕ) (hi : i+4 ≤ r) :
    block f i 4%8=0 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have h₁ := ih (by omega)
    have h₂ := block_last f i 4
    change f i+block f (i+1) 4=block f i 4+f (i+4) at h₂
    rw [hp i (by omega)] at h₂
    omega

theorem initial_four_zero {f : ℕ → ℤ} {r : ℕ} (hr : 12 ≤ r)
    (h8 : ∀ i,i+8≤r → block f i 8%8=0)
    (h12 : ∀ i,i+12≤r → block f i 12%8=0) : block f 0 4%8=0 := by
  have h := h12 0 (by omega)
  have h' := h8 4 (by omega)
  have he := block_add f 0 4 8
  change block f 0 12 = block f 0 4+block f 4 8 at he
  omega

theorem period_total_mod2 {f : ℕ → ℤ} {r : ℕ} (hp : Period f 4 r)
    (h0 : block f 0 4%8=0) (q n : ℕ) (hn : 4*q+n ≤ r) :
    block f 0 (4*q+n)%2=block f 0 n%2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4*(q+1)+n=4+(4*q+n) by omega,block_add]
    have h := block_period hp 0 (4*q+n) (by omega)
    rw [h]
    have hh := ih (by omega)
    omega

theorem period_total_remainder {f : ℕ → ℤ} {r : ℕ} (hp : Period f 4 r)
    (h0 : block f 0 4%8=0) : block f 0 r%2=block f 0 (r%4)%2 := by
  have h := period_total_mod2 hp h0 (r/4) (r%4) (by omega)
  rw [show 4*(r/4)+r%4=r by omega] at h
  exact h

end P113Ternary
