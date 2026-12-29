import RankFiveAmbientRank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
abbrev V := Fin 8→ℚ

/-- Order e,n,v,w,a,p,q,z. Table is exact, not an imported search result.
In W the extra nil operator N sends v↦p,w↦q,q↦a, and
A sends w↦a,p↦−a,a↦z; B=I/2+N. -/
def prod (x y:V) : V :=
  ![x 0*y 0,
    x 0*y 0+(x 0*y 1+x 1*y 0)/2,
    x 0*y 1+x 1*y 0+(x 0*y 2+x 2*y 0)/2,
    x 1*y 1+(x 0*y 3+x 3*y 0)/2,
    (x 0*y 4+x 4*y 0)/2+x 0*y 6+x 6*y 0+x 1*y 3+x 3*y 1-(x 1*y 5+x 5*y 1),
    (x 0*y 5+x 5*y 0)/2+x 0*y 2+x 2*y 0,
    (x 0*y 6+x 6*y 0)/2+x 0*y 3+x 3*y 0,
    (x 0*y 7+x 7*y 0)/2+x 1*y 4+x 4*y 1]

theorem right_add (x y z:V):prod x (y+z)=prod x y+prod x z:=by
  funext i; fin_cases i <;> simp [prod,Pi.add_apply] <;> ring
theorem right_smul (c:ℚ)(x y:V):prod x (c • y)=c • prod x y:=by
  funext i; fin_cases i <;> simp [prod,Pi.smul_apply,smul_eq_mul] <;> ring
theorem left_add (x y z:V):prod (x+y) z=prod x z+prod y z:=by
  funext i; fin_cases i <;> simp [prod,Pi.add_apply] <;> ring
theorem left_smul (c:ℚ)(x y:V):prod (c • x) y=c • prod x y:=by
  funext i; fin_cases i <;> simp [prod,Pi.smul_apply,smul_eq_mul] <;> ring
def m : Mul ℚ V where
  toFun x:={toFun:=prod x,map_add':=right_add x,map_smul':=(fun c y=>right_smul c x y)}
  map_add':=by intro x y; apply LinearMap.ext; intro z; exact left_add x y z
  map_smul':=by intro c x; apply LinearMap.ext; intro y; exact left_smul c x y
theorem m_apply (x y:V) : m x y=prod x y := rfl
def wt : V→ₗ[ℚ] ℚ where
  toFun x:=x 0
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def b (i:Fin 8) : V:=fun j=>if j=i then 1 else 0
end RankFiveSharpFourWitness
