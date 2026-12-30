import P113TernaryWindows

/-! Candidate: actual syntax of terms in one ternary operation and
integer coefficient list-functional. No constants, as in Zhuk's B_h. -/
namespace P113Ternary

inductive Tm (r : ℕ)
  | var : Fin r → Tm r
  | op : Tm r → Tm r → Tm r → Tm r

def Tm.eval {r : ℕ} {A : Type*} (m : A → A → A → A)
    (z : Fin r → A) : Tm r → A
  | .var i => z i
  | .op a b c => m (a.eval m z) (b.eval m z) (c.eval m z)

def Tm.coeff {r : ℕ} : Tm r → ℕ → ℤ
  | .var a => fun i => if i=a.val then 1 else 0
  | .op a b c => fun i => a.coeff i-b.coeff i+c.coeff i

theorem block_combination (f g h : ℕ → ℤ) (i n : ℕ) :
    block (fun j => f j-g j+h j) i n=block f i n-block g i n+block h i n := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih => simp only [block,ih]; omega

theorem block_indicator (a i n : ℕ) :
    block (fun j => if j=a then (1:ℤ) else 0) i n=
      if i≤a ∧ a<i+n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    simp only [block,ih]
    split_ifs <;> omega

/-- Each actual term has signed integer projection coefficients summing
to one, not merely a residue equation postulated on an arbitrary map. -/
theorem Tm.coeff_sum {r : ℕ} (t : Tm r) : block t.coeff 0 r=1 := by
  induction t with
  | var a => simp [Tm.coeff,block_indicator,a.isLt]
  | op a b c ha hb hc =>
    simp only [Tm.coeff,block_combination,ha,hb,hc]
    decide

theorem occupied_combination (f g h : ℕ → ℤ) (i : ℕ) (w : List Letter) :
    occupiedSum (fun j => f j-g j+h j) i w=
      occupiedSum f i w-occupiedSum g i w+occupiedSum h i w := by
  induction w generalizing i with
  | nil => simp [occupiedSum]
  | cons a w ih => cases a <;> simp [occupiedSum,ih] <;> omega

theorem occupied_indicator_before {a i : ℕ} (ha : a<i) (w : List Letter) :
    occupiedSum (fun j => if j=a then (1:ℤ) else 0) i w=0 := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    have hn : i≠a := by omega
    have hh := ih (i:=i+1) (by omega)
    cases b <;> simp [occupiedSum,hn,hh]

theorem occupied_indicator (i a : ℕ) (w : List Letter) :
    occupiedSum (fun j => if j=i+a then (1:ℤ) else 0) i w=
      if w[a]?.getD Letter.o=Letter.o then 0 else 1 := by
  induction w generalizing i a with
  | nil => simp [occupiedSum]
  | cons b w ih =>
    cases a with
    | zero =>
      have hh := occupied_indicator_before (a:=i) (i:=i+1) (by omega) w
      cases b <;> simp [occupiedSum,hh]
    | succ a =>
      have hn : i≠i+(a+1) := by omega
      have he : i+(a+1)=i+1+a := by omega
      have hn' : i≠i+1+a := by omega
      cases b <;> simp [occupiedSum,hn',he,ih]

end P113Ternary
