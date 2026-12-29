import Q0NativeUpper
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! UNCOMPILED new literal F3 exceptional algebra. Independent of the
previously denied fixed-table combined/GF9 action. No execution implied. -/
noncomputable section
namespace P036F3Literal
open Q0Native
open scoped BigOperators
abbrev K:=ZMod 3
instance prime3 : Fact (Nat.Prime 3):=⟨by decide⟩
abbrev W:=Fin 6 → K
abbrev V:=K×(K×W)
def J(x:W):W:=![x 1,x 3,-x 4,0,-x 5,0]
def A(x:W):W:=![x 2,x 4,-x 3,x 5,0,0]
def v:W:=![0,0,0,0,0,-1]
def H(x:W):W:=J x+A x
def product(x y:V):V:=
  (x.1*y.1,x.1*y.2.1+y.1*x.2.1,
   x.1 • (y.2.2+J y.2.2)+y.1 • (x.2.2+J x.2.2)+
   (x.1*y.2.1+y.1*x.2.1) • v+
   x.2.1 • A y.2.2+y.2.1 • A x.2.2)

theorem product_add_right(x y z:V):product x (y+z)=product x y+product x z:=by
  apply Prod.ext
  · simp [product,mul_add]
  · apply Prod.ext
    · simp [product,mul_add] <;> ring
    · funext i;fin_cases i <;> simp [product,J,A,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem product_smul_right(t:K)(x y:V):product x (t • y)=t • product x y:=by
  apply Prod.ext
  · simp [product,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [product,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;> simp [product,J,A,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem product_comm(x y:V):product x y=product y x:=by
  apply Prod.ext
  · simp [product,mul_comm]
  · apply Prod.ext
    · simp [product] <;> ring
    · funext i;fin_cases i <;> simp [product,J,A,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def m:Mul K V where
  toFun x:={toFun:=product x,map_add':=product_add_right x,map_smul':=fun t y=>product_smul_right t x y}
  map_add' x y:=by
    apply LinearMap.ext
    intro z
    change product (x+y) z=product x z+product y z
    rw [product_comm (x+y) z,product_add_right,product_comm z x,product_comm z y]
  map_smul' t x:=by
    apply LinearMap.ext
    intro y
    change product (t • x) y=t • product x y
    rw [product_comm (t • x) y,product_smul_right,product_comm y x]

def weight:V→ₗ[K]K where
  toFun:=Prod.fst
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def liftW:W→ₗ[K]V where
  toFun x:=(0,0,x)
  map_add' _ _:=by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
  map_smul' _ _:=by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp
def p:V:=(1,0,0)
def n:V:=(0,1,0)
def E:V:=p+n
def S:Submodule K V where
  carrier:={x|x.1=0∧x.2.1=0}
  zero_mem':=⟨rfl,rfl⟩
  add_mem':=by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩;simp [hx,hx',hy,hy']
  smul_mem':=by rintro c x ⟨hx,hx'⟩;simp [hx,hx']
theorem weight_E:weight E=1:=by norm_num [weight,E,p,n]

theorem split:Split weight E n S:=by
  have hW:S≤LinearMap.ker weight:=by intro x hx;exact hx.1
  refine ⟨weight_E,rfl,hW,by intro h;exact one_ne_zero h.2,?_⟩
  apply le_antisymm
  · exact sup_le (Submodule.span_le.mpr (by intro x hx;rcases Set.mem_singleton_iff.mp hx with rfl;rfl)) hW
  · intro x hx
    change x.1=0 at hx
    apply Submodule.mem_sup.mpr
    refine ⟨x.2.1 • n,Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
      (0,0,x.2.2),⟨rfl,rfl⟩,?_⟩
    apply Prod.ext
    · simpa [n] using hx.symm
    · apply Prod.ext
      · simp [n]
      · funext i;simp [n]

theorem p_idempotent:weight p=1∧m p p=p:=by
  refine ⟨rfl,?_⟩
  apply Prod.ext
  · norm_num [m,product,p]
  · apply Prod.ext
    · norm_num [m,product,p]
    · funext i;fin_cases i <;> norm_num [m,product,p,J,A,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

def eu(i:Fin 6):W:=fun j=>if j=i then 1 else 0
theorem W_expand(x:W):x=∑i:Fin 6,x i • eu i:=by
  funext j
  simp [Finset.sum_apply,eu,Pi.smul_apply,smul_eq_mul,mul_ite]
theorem V_expand(x:V):x=x.1 • p+x.2.1 • n+liftW x.2.2:=by
  apply Prod.ext
  · simp [p,n,liftW,smul_eq_mul]
  · apply Prod.ext
    · simp [p,n,liftW,smul_eq_mul]
    · funext i;simp [p,n,liftW,Pi.add_apply,Pi.smul_apply]

theorem A3v:A (A (A v))=eu 0:=by funext i;fin_cases i <;> decide
theorem guard_fails:A (A (A v))≠0:=by
  rw [A3v];intro h
  have hh:=congrFun h 0
  have hf:(1:K)=0:=by simpa [eu] using hh
  exact one_ne_zero hf

#print axioms product_comm
#print axioms split
#print axioms p_idempotent
#print axioms guard_fails
end P036F3Literal
