import IARCover1943Terminal
open scoped BigOperators
open IARCover1943
#print axioms unique_excess_pair
#print axioms point_total
#print axioms pair_row
#print axioms triple_row
#print axioms pair_lower
#print axioms point_lower
#print axioms point_excess_total
#print axioms pair_excess_row
#print axioms critical_profile

def e2 : Fin 2 → Nat := fun _ => 1
def g2 : Fin 2 → Fin 2 → Nat := fun x y => if x = y then 0 else 3
example : (∑ x, e2 x) = 2 := by decide
example : ∀ x, ∑ y, g2 x y = 3 * e2 x := by decide
example : ∀ x y, g2 x y = g2 y x := by decide
example : ∀ x, g2 x x = 0 := by decide
