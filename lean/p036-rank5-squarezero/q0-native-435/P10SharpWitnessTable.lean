import Q0NativeUpper
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! UNCOMPILED candidate: literal 14-dimensional rational sharp-10
witness. Every coordinate is specified; no opaque certificate or
quotient-search oracle. N/A label N denotes J=T−3/2, not ker weight. -/
noncomputable section
namespace P10SharpWitness
open Q0Native
open scoped BigOperators
abbrev W := Fin 12 → ℚ
abbrev V := ℚ × (ℚ × W)
def J(x:W):W:=![(-x 1)+x 2,(2:ℚ)*x 1+(-2:ℚ)*x 4,(2:ℚ)*x 1+(-2:ℚ)*x 4,x 6,(2:ℚ)*x 1+(-2:ℚ)*x 4+x 7,x 9,0,0,x 10,x 11,0,0]
def A(x:W):W:=![x 3+(-x 5),(4:ℚ)*x 5+x 6,(4:ℚ)*x 5+x 9,(-x 8),(4:ℚ)*x 5,(-x 8),x 10,x 11,0,0,0,0]
def v:W:=![0,0,0,0,0,0,0,0,0,0,1,0]
def w:W:=![0,0,0,0,0,0,0,0,0,0,0,1]
def T(x:W):W:=(3/2:ℚ) • x+J x
def product(x y:V):V:=
  (x.1*y.1,(3/2:ℚ)*(x.1*y.2.1+y.1*x.2.1),
   x.1 • T y.2.2+y.1 • T x.2.2+
    (x.1*y.2.1+y.1*x.2.1) • v+(x.2.1*y.2.1) • w+
    x.2.1 • A y.2.2+y.2.1 • A x.2.2)

theorem product_add_right(x y z:V):product x (y+z)=product x y+product x z:=by
  apply Prod.ext
  · simp [product,mul_add]
  · apply Prod.ext
    · simp [product] <;> ring
    · funext i;fin_cases i <;> simp [product,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem product_smul_right(c:ℚ)(x y:V):product x (c • y)=c • product x y:=by
  apply Prod.ext
  · simp [product,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [product,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;> simp [product,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem product_comm(x y:V):product x y=product y x:=by
  apply Prod.ext
  · simp [product,mul_comm]
  · apply Prod.ext
    · simp [product] <;> ring
    · funext i;fin_cases i <;> simp [product,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def m:Mul ℚ V where
  toFun x:={toFun:=product x,map_add':=product_add_right x,map_smul':=fun c y=>product_smul_right c x y}
  map_add' x y:=by
    apply LinearMap.ext
    intro z
    change product (x+y) z=product x z+product y z
    rw [product_comm (x+y) z,product_add_right,product_comm z x,product_comm z y]
  map_smul' c x:=by
    apply LinearMap.ext
    intro y
    change product (c • x) y=c • product x y
    rw [product_comm (c • x) y,product_smul_right,product_comm y x]

def weight:V→ₗ[ℚ]ℚ where
  toFun:=Prod.fst
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def liftW:W→ₗ[ℚ]V where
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
def n0:V:=(0,1,0)
def E:V:=p+n0
def S:Submodule ℚ V where
  carrier:={x|x.1=0∧x.2.1=0}
  zero_mem':=⟨rfl,rfl⟩
  add_mem':=by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩;simp [hx,hx',hy,hy']
  smul_mem':=by rintro c x ⟨hx,hx'⟩;simp [hx,hx']
theorem mem_S(x:V):x∈S↔x.1=0∧x.2.1=0:=Iff.rfl
theorem weight_E:weight E=1:=by norm_num [weight,E,p,n0]
theorem split:Split weight E n0 S:=by
  have hW:S≤LinearMap.ker weight:=by intro x hx;exact hx.1
  refine ⟨weight_E,rfl,hW,by intro h;exact one_ne_zero h.2,?_⟩
  apply le_antisymm
  · exact sup_le (Submodule.span_le.mpr (by intro x hx;rcases Set.mem_singleton_iff.mp hx with rfl;rfl)) hW
  · intro x hx
    change x.1=0 at hx
    apply Submodule.mem_sup.mpr
    refine ⟨x.2.1 • n0,Submodule.smul_mem _ _ (Submodule.subset_span (by simp)),
      (0,0,x.2.2),⟨rfl,rfl⟩,?_⟩
    apply Prod.ext
    · simpa [n0] using hx.symm
    · apply Prod.ext
      · simp [n0]
      · funext i;simp [n0]
theorem p_idempotent:weight p=1∧m p p=p:=by
  refine ⟨rfl,?_⟩
  apply Prod.ext
  · norm_num [m,product,p]
  · apply Prod.ext
    · norm_num [m,product,p]
    · funext i;fin_cases i <;> norm_num [m,product,p,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
theorem quotient_nonzero:m E n0∉S:=by
  intro h
  have hh:=h.2
  norm_num [m,product,E,p,n0] at hh
def eu(i:Fin 12):W:=fun j=>if j=i then 1 else 0
theorem W_expand(x:W):x=∑i:Fin 12,x i • eu i:=by
  funext j
  simp [Finset.sum_apply,eu,Pi.smul_apply,smul_eq_mul,mul_ite]
theorem V_expand(x:V):x=x.1 • p+x.2.1 • n0+liftW x.2.2:=by
  apply Prod.ext
  · simp [p,n0,liftW,smul_eq_mul]
  · apply Prod.ext
    · simp [p,n0,liftW,smul_eq_mul]
    · funext i;simp [p,n0,liftW,Pi.add_apply,Pi.smul_apply]
#print axioms product_comm
#print axioms split
#print axioms p_idempotent
#print axioms quotient_nonzero
end P10SharpWitness
