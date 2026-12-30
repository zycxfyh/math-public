import P032WeightedDynkin
/- Optional thin delta for P032WeightedDynkin after its own qualification.
This proves exact nonzero integral test on repeated right-nested words; no PBW,
strict Koszul, or general Lie-algebra assertion. Append after the namespace end.
UNCOMPILED (no device allocated). -/
namespace P032.Shuffle
variable {α : Type*} [DecidableEq α]

/-- The sum test of coefficients of all words ending in the chosen letter. -/
def terminalWeight (b : α) : List α → ℤ
  | [] => 0
  | [a] => if a=b then 1 else 0
  | _::a::w => terminalWeight b (a::w)

theorem terminalWeight_prefix_other (a b : α) (hab : a≠b) (w : List α) :
    terminalWeight b (a::w)=terminalWeight b w := by
  cases w with
  | nil => simp [terminalWeight,hab]
  | cons x xs => rfl

theorem terminalWeight_append (a b : α) (w : List α) :
    terminalWeight b (w++[a]) = if a=b then 1 else 0 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [terminalWeight]
    | cons y ys => simpa [terminalWeight] using ih

/-- The repeated bracket has a coefficient test exactly one in every degree.
The right correction term ends in the other letter a, hence contributes zero. -/
theorem dynkin_repeated_nonzero (L : α→Bool) (a b : α)
    (hab : a≠b) (hb : L b=true) (n : ℕ) :
    eval (dynkin L (List.replicate n a++[b])) (terminalWeight b)=1 := by
  induction n with
  | zero => simp [dynkin,terminalWeight,hb,eval]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,
      dynkin_prefix L a (List.replicate n a++[b]) (by simp),eval_bracketPrefix]
    have hp : (fun w : List α=>terminalWeight b (a::w))=terminalWeight b :=
      funext (terminalWeight_prefix_other a b hab)
    have ha : (fun w : List α=>terminalWeight b (w++[a]))=(fun _=>0) := by
      funext w
      simp [terminalWeight_append,hab]
    rw [hp,ha,eval_zero,mul_zero,sub_zero,ih]

/-- A discarded terminal letter is not such a witness, even at degree two. -/
theorem dynkin_repeated_discarded (L : α→Bool) (a b : α) (hb : L b=false) (n : ℕ) :
    eval (dynkin L (List.replicate n a++[b])) (terminalWeight b)=0 := by
  rw [dynkin_last_zero L b hb]
  rfl

#print axioms dynkin_repeated_nonzero
#print axioms dynkin_repeated_discarded
end P032.Shuffle