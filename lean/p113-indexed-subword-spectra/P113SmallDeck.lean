import P113TernaryWindows

/-! Candidate only. Effective A.10 support obstructions at deck orders one
and two. The order-three words and their checked recursive deck model
are reused, not redefined. -/
namespace P113Ternary
open Letter

def ObservesAt (d m r : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ w : List Letter, w.length = r → Sym d w → occupiedSum f 0 w % (m:ℤ) = 0

theorem small_sym1 (w : List Letter)
    (h : ∀ a,occ [a] w=occ (flip [a]) w) : Sym 1 w := by
  intro p hp
  cases p with
  | nil => simp [flip]
  | cons a p =>
    cases p with
    | nil => exact h a
    | cons b p => simp at hp <;> omega

theorem small_sym2 (w : List Letter)
    (h₁ : ∀ a,occ [a] w=occ (flip [a]) w)
    (h₂ : ∀ a b,occ [a,b] w=occ (flip [a,b]) w) : Sym 2 w := by
  intro p hp
  cases p with
  | nil => simp [flip]
  | cons a p =>
    cases p with
    | nil => exact h₁ a
    | cons b p =>
      cases p with
      | nil => exact h₂ a b
      | cons c p => simp at hp <;> omega

theorem w2_sym1 : Sym 1 [x,y] := by
  apply small_sym1
  intro a; cases a <;> decide

theorem w3gap_sym1 : Sym 1 [x,o,y] := by
  apply small_sym1
  intro a; cases a <;> decide

theorem w4_sym2 : Sym 2 [x,y,y,x] := by
  apply small_sym2
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide

theorem w5gap_sym2 : Sym 2 [x,y,o,y,x] := by
  apply small_sym2
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide

theorem w6gap_sym2 : Sym 2 [x,y,o,o,y,x] := by
  apply small_sym2
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide

theorem w7spread_sym2 : Sym 2 [x,o,y,o,y,o,x] := by
  apply small_sym2
  · intro a; cases a <;> decide
  · intro a b; cases a <;> cases b <;> decide

theorem observed_at_window {d m r : ℕ} {f : ℕ → ℤ}
    (hf : ObservesAt d m r f) {w : List Letter} (hw : Sym d w)
    (i : ℕ) (hi : i+w.length≤r) : occupiedSum f i w%(m:ℤ)=0 := by
  let v := padRight (r-(i+w.length)) (padLeft i w)
  have hv : v.length=r := by dsimp [v]; simp <;> omega
  have hs : Sym d v := sym_padRight (sym_padLeft hw i) _
  have h := hf v hv hs
  dsimp [v] at h
  rw [occupied_padRight,occupied_padLeft] at h
  simpa using h

def pairSum (f : ℕ → ℤ) (i : ℕ) := f i+f (i+1)

theorem pair_observations1 {r : ℕ} {f : ℕ → ℤ} (h : ObservesAt 1 4 r f) :
    (∀ i,i+2≤r → pairSum f i%4=0) ∧
    (∀ i,i+3≤r → (f i+f (i+2))%4=0) := by
  constructor
  · intro i hi
    have hh := observed_at_window h w2_sym1 i (by simpa using hi)
    simpa [occupiedSum,pairSum] using hh
  · intro i hi
    have hh := observed_at_window h w3gap_sym1 i (by simpa using hi)
    simp [occupiedSum,Nat.add_assoc] at hh
    omega

theorem pair_observations2 {r : ℕ} {f : ℕ → ℤ} (h : ObservesAt 2 8 r f) :
    (∀ i,i+4≤r → (pairSum f i+pairSum f (i+2))%8=0) ∧
    (∀ i,i+5≤r → (pairSum f i+pairSum f (i+3))%8=0) ∧
    (∀ i,i+6≤r → (pairSum f i+pairSum f (i+4))%8=0) ∧
    (∀ i,i+7≤r → (f i+f (i+2)+f (i+4)+f (i+6))%8=0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hh := observed_at_window h w4_sym2 i (by simpa using hi)
    simp [occupiedSum,Nat.add_assoc] at hh
    simp [pairSum,Nat.add_assoc] <;> omega
  · intro i hi
    have hh := observed_at_window h w5gap_sym2 i (by simpa using hi)
    simp [occupiedSum,Nat.add_assoc] at hh
    simp [pairSum,Nat.add_assoc] <;> omega
  · intro i hi
    have hh := observed_at_window h w6gap_sym2 i (by simpa using hi)
    simp [occupiedSum,Nat.add_assoc] at hh
    simp [pairSum,Nat.add_assoc] <;> omega
  · intro i hi
    have hh := observed_at_window h w7spread_sym2 i (by simpa using hi)
    simp [occupiedSum,Nat.add_assoc] at hh
    omega

end P113Ternary
