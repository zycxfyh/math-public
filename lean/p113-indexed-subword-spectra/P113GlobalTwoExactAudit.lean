import P113GlobalTwoExact

namespace P113Ternary
open P113ModTwoTriple

theorem bool_mod_two_trade :
    ∀ p:List Bool,p.length≤2→
      dc [false,false,true] p%2=dc [true,false,false] p%2 := by
  intro p hp
  cases p with
  | nil => decide
  | cons a p =>
    cases p with
    | nil => cases a <;> decide
    | cons b p =>
      cases p with
      | nil => cases a <;> cases b <;> decide
      | cons c p => simp at hp <;> omega

example : ([false,false,true] : List Bool) ≠ [true,false,false] := by decide

/-- A first-coordinate projection on three arguments is not guaranteed
symmetric for N=2; the Maltsev identities are really used. -/
example (m:Bool→Bool→Bool→Bool) :
    ¬GlobalModSym (.var (0:Fin 3) : Tm 3) m false 2 2 := by
  intro h
  have he:=h [false,false,true] [true,false,false] (by decide)
      (by decide) bool_mod_two_trade
  change false=true at he
  contradiction

#print axioms bool_mod_two_trade
#print axioms P113ModTwoTriple.maltsev_triple_good_modulus
#print axioms original_global_order_two_exact
end P113Ternary
