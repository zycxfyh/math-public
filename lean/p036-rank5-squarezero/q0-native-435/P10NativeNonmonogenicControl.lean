import Q0NativeWitness

/-! Actual rational countercontrol candidate: old structural word
conclusion fails if genuine generation is dropped. This does not
contradict the original monogenic statement or P10. UNCOMPILED. -/
noncomputable section
namespace P10NativeNonmonogenicControl
open Q0Native Q0NativeWitness
open scoped BigOperators

/-- T=p|W=1/2, A=n|W regular length-four chain,
p*n=n+v, n²=−4w, where v,w,b,z are the four W basis vectors. -/
def badProduct(x y:V):V:=
  (x.1*y.1,x.1*y.2.1+y.1*x.2.1,
    ![x.1*y.2.1+y.1*x.2.1+(x.1*y.2.2 0+y.1*x.2.2 0)/2,
      -4*x.2.1*y.2.1+(x.1*y.2.2 1+y.1*x.2.2 1)/2+
        x.2.1*y.2.2 0+y.2.1*x.2.2 0,
      (x.1*y.2.2 2+y.1*x.2.2 2)/2+x.2.1*y.2.2 1+y.2.1*x.2.2 1,
      (x.1*y.2.2 3+y.1*x.2.2 3)/2+x.2.1*y.2.2 2+y.2.1*x.2.2 2])

theorem bad_add_right(x y z:V):badProduct x (y+z)=badProduct x y+badProduct x z:=by
  apply Prod.ext
  · simp [badProduct,mul_add]
  · apply Prod.ext
    · simp [badProduct,mul_add,add_mul] <;> ring
    · funext i;fin_cases i <;> simp [badProduct,Pi.add_apply] <;> ring

theorem bad_smul_right(c:ℚ)(x y:V):badProduct x (c • y)=c • badProduct x y:=by
  apply Prod.ext
  · simp [badProduct,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [badProduct,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;> simp [badProduct,Pi.smul_apply,smul_eq_mul] <;> ring

theorem bad_comm(x y:V):badProduct x y=badProduct y x:=by
  apply Prod.ext
  · simp [badProduct,mul_comm]
  · apply Prod.ext
    · simp [badProduct] <;> ring
    · funext i;fin_cases i <;> simp [badProduct] <;> ring

def bad:Mul ℚ V where
  toFun x:={toFun:=badProduct x,map_add':=bad_add_right x,map_smul':=fun c y=>bad_smul_right c x y}
  map_add' x y:=by
    apply LinearMap.ext
    intro z
    change badProduct (x+y) z=badProduct x z+badProduct y z
    rw [bad_comm (x+y) z,bad_add_right,bad_comm z x,bad_comm z y]
  map_smul' c x:=by
    apply LinearMap.ext
    intro y
    change badProduct (c • x) y=c • badProduct x y
    rw [bad_comm (c • x) y,bad_smul_right,bad_comm y x]

/-- Actual homogeneous principal rank-five identity,
X(X−1)^2(X−1/2)^2. -/
theorem bad_principal_five(x:V):
    pp bad x 4-(3*weight x) • pp bad x 3+
      ((13/4:ℚ)*(weight x)^2) • pp bad x 2-
      ((3/2:ℚ)*(weight x)^3) • pp bad x 1+
      ((1/4:ℚ)*(weight x)^4) • pp bad x 0=0:=by
  apply Prod.ext
  · simp [pp,bad,badProduct,weight,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [pp,bad,badProduct,weight,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;>
      simp [pp,bad,badProduct,weight,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring

theorem bad_train_five:TrainAt bad weight 4:=by
  refine ⟨fun i=>if i=3 then -3 else if i=2 then 13/4 else if i=1 then -3/2 else 1/4,?_⟩
  intro x
  have hh:=bad_principal_five x
  norm_num [Finset.sum_range_succ,pp] at hh ⊢
  linear_combination (norm:=module) hh

theorem bad_p_idempotent:weight p=1∧bad p p=p:=by
  constructor
  · rfl
  · apply Prod.ext
    · norm_num [bad,badProduct,p]
    · apply Prod.ext
      · norm_num [bad,badProduct,p]
      · funext i;fin_cases i <;> norm_num [bad,badProduct,p]

theorem bad_word3:bad n0 (bad n0 (bad n0 v))=z:=by
  apply Prod.ext
  · norm_num [bad,badProduct,n0,v,z]
  · apply Prod.ext
    · norm_num [bad,badProduct,n0,v,z]
    · funext i;fin_cases i <;> norm_num [bad,badProduct,n0,v,z]

theorem bad_seed2:bad n0 (bad n0 (bad n0 n0))=(-4:ℚ) • z:=by
  apply Prod.ext
  · norm_num [bad,badProduct,n0,z]
  · apply Prod.ext
    · norm_num [bad,badProduct,n0,z]
    · funext i;fin_cases i <;> norm_num [bad,badProduct,n0,z,Pi.smul_apply,smul_eq_mul]

def properClosed:Submodule ℚ V where
  carrier:={x|x.2.2 0=2*(x.2.1-x.1)∧x.2.2 1= -4*(x.2.1-x.1)}
  zero_mem':=by norm_num
  add_mem':=by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor <;> simp [Pi.add_apply,hx,hx',hy,hy'] <;> ring
  smul_mem':=by
    rintro c x ⟨hx,hx'⟩
    constructor <;> simp [Pi.smul_apply,smul_eq_mul,hx,hx'] <;> ring

-- The actual closure proof is explicit, not a span-ranking assumption.
theorem bad_closed:∀x∈properClosed,∀y∈properClosed,bad x y∈properClosed:=by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
  constructor <;> simp [bad,badProduct,hx,hx',hy,hy'] <;> ring

theorem bad_not_generated:¬OriginalGenerated bad E:=by
  intro h
  have he:E∈properClosed:=by constructor <;> norm_num [E,p,n0,Pi.add_apply]
  have ht:=h properClosed he bad_closed
  have hv:v∈properClosed:=by rw [ht];exact Submodule.mem_top
  have hh: v.2.2 0=2*(v.2.1-v.1):=hv.1
  norm_num [v] at hh

theorem bad_except_gen:
    Split weight E n0 S ∧ Baric bad weight ∧
    (∀x y,bad x y=bad y x) ∧
    (∀x∈S,bad E x∈S) ∧
    (∀x∈LinearMap.ker weight,∀y∈LinearMap.ker weight,bad x y∈S) ∧
    (∀x∈S,∀y∈S,bad x y=0) ∧
    RankAtMostFive bad weight:=by
  refine ⟨split,by intro x y;rfl,bad_comm,?_,?_,?_,⟨4,le_rfl,bad_train_five⟩⟩
  · intro x hx
    exact ⟨by simp [bad,badProduct,E,p,n0,hx.1],by simp [bad,badProduct,E,p,n0,hx.1,hx.2]⟩
  · intro x hx y hy
    exact ⟨by simp [bad,badProduct,show x.1=0 from hx],
      by simp [bad,badProduct,show x.1=0 from hx,show y.1=0 from hy]⟩
  · intro x hx y hy
    apply Prod.ext
    · simp [bad,badProduct,hx.1]
    · apply Prod.ext
      · simp [bad,badProduct,hx.1,hx.2,hy.1,hy.2]
      · funext i;fin_cases i <;> simp [bad,badProduct,hx.1,hx.2,hy.1,hy.2]

#print axioms bad_principal_five
#print axioms bad_not_generated
#print axioms bad_word3
#print axioms bad_seed2
#print axioms bad_except_gen
end P10NativeNonmonogenicControl
