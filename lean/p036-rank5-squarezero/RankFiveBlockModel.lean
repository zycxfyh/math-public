import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import RankFivePencilCore

namespace RankFiveBlockModel
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Coordinate data in N=K n ⊕ W. The ambient commutative algebra has
weight-zero N, W²=0, nW=A(W), n²=w0, eW=B(W), en=ε n+v,
e²=e+a n+d0. No associativity is imposed. -/
structure Data (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  a : K
  ε : K
  d0 : W
  v : W
  w0 : W
  A : Module.End K W
  B : Module.End K W

def D (d : Data K W) (β : K) : Module.End K W := d.B+β • d.A
def alpha (d : Data K W) (β : K) : K := d.a+(2*d.ε-1)*β
def col (d : Data K W) (β : K) (w : W) : W := d.v+β • d.w0+d.A w
def baseY (d : Data K W) (β : K) : W := d.d0+(2*β) • d.v+β^2 • d.w0
def defectY (d : Data K W) (β : K) (w : W) : W :=
  baseY d β+(2:K) • (D d β) w-w
def defect (d : Data K W) (β : K) (w : W) : K×W :=
  (alpha d β,defectY d β w)

/-- Exact coordinate action of L_(e+βn+w) on N. -/
def step (d : Data K W) (β : K) (w : W) (z : K×W) : K×W :=
  (d.ε*z.1,z.1 • col d β w+(D d β) z.2)

def stepMinus (d : Data K W) (β : K) (w : W) (z : K×W) : K×W :=
  (0,z.1 • col d β w+(D d β) z.2-d.ε • z.2)

theorem stepMinus_exact (d : Data K W) (β : K) (w : W) (z : K×W) :
    stepMinus d β w z = step d β w z - d.ε • z := by
  ext <;> simp [stepMinus,step,smul_eq_mul]

def sq (T : Module.End K W) (w : W) : W := T (T w)
def CubeZero (T : Module.End K W) : Prop := ∀w,T (T (T w))=0

#print axioms stepMinus_exact
end RankFiveBlockModel
