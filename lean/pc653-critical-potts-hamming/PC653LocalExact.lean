/- Exact finite arithmetic for the local q=4 critical Potts law.
No sampling, no floating point, no external certificate oracle. -/
import Init.Data.Rat.Lemmas
import Init.Data.Fin.Lemmas
import Init.Omega

namespace PC653Numeric
abbrev Color := Fin 4

def cnt (a b c d : Fin 4) (i : Color) : Nat :=
  if i=0 then a.val else if i=1 then b.val else if i=2 then c.val else d.val

def w (cs : Color→Nat) (j i : Color) : Nat :=
  3^(cs i+(if j=i then 1 else 0))
def sumNat (f : Color→Nat) : Nat := f 0+f 1+f 2+f 3
def sumRat (f : Color→Rat) : Rat := f 0+f 1+f 2+f 3
def p (cs : Color→Nat) (j i : Color) : Rat :=
  (w cs j i : Rat)/(sumNat (w cs j) : Rat)
def absR (x : Rat) : Rat := if x<0 then -x else x
def tv (cs : Color→Nat) : Rat :=
  sumRat (fun i => absR (p cs 0 i-p cs 1 i))/2

/-- Every common count is at most three; this finite universal predicate checks
all 4^4 tuples with sum exactly three, i.e. the 20 count compositions. -/
theorem tv_upper :
    ∀ a b c d : Fin 4, a.val+b.val+c.val+d.val=3 →
      tv (cnt a b c d) ≤ (63:Rat)/160 := by decide +kernel

theorem tv_eq_iff :
    ∀ a b c d : Fin 4, a.val+b.val+c.val+d.val=3 →
      (tv (cnt a b c d)=(63:Rat)/160 ↔
        ((a=1 ∧ b=2 ∧ c=0 ∧ d=0) ∨ (a=2 ∧ b=1 ∧ c=0 ∧ d=0))) := by decide +kernel

def sampleCnt : Color→Nat := cnt 1 2 0 0

/-- Integer masses at denominator 160. Rows are old, columns new. -/
def couplingNumerator (a b : Color) : Nat :=
  if a=b then
    if a=0 then 15 else if a=1 then 72 else 5
  else if b=1 then
    if a=0 then 57 else if a=2 ∨ a=3 then 3 else 0
  else 0
def couplingMass (a b : Color) : Rat := (couplingNumerator a b : Rat)/160

theorem coupling_nonneg :
    ∀ a b : Color, 0≤couplingMass a b := by decide +kernel
theorem coupling_old_marginal :
    ∀ a : Color, sumRat (couplingMass a) = p sampleCnt 0 a := by decide +kernel
theorem coupling_new_marginal :
    ∀ b : Color, sumRat (fun a => couplingMass a b) = p sampleCnt 1 b := by decide +kernel
theorem coupling_total :
    sumRat (fun a=>sumRat (couplingMass a)) = 1 := by decide +kernel
theorem coupling_mismatch :
    sumRat (fun a=>sumRat (fun b=>if a=b then 0 else couplingMass a b))
      = (63:Rat)/160 := by decide +kernel

theorem local_gap_control :
    p sampleCnt 1 1 - p sampleCnt 0 1 = (63:Rat)/160 := by decide +kernel
example : ¬tv sampleCnt ≤ (1:Rat)/4 := by decide +kernel
example : (4:Rat)*tv sampleCnt - 1 = 23/40 := by decide +kernel

#print axioms tv_upper
#print axioms tv_eq_iff
#print axioms coupling_old_marginal
#print axioms coupling_new_marginal
#print axioms coupling_total
#print axioms coupling_mismatch
#print axioms local_gap_control
end PC653Numeric
