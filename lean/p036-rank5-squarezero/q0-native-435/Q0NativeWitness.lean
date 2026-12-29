import Q0NativeUpper
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Pi

/- Same literal six-dimensional witness; only the imports and namespace
are changed to use the independent definition-only 4.35 semantic
projection. No previous compiled object is consumed. -/
noncomputable section
namespace Q0NativeWitness
open Q0Native
open scoped BigOperators
abbrev W := Fin 4 → ℚ
abbrev V := ℚ × (ℚ × W)
def weight:V→ₗ[ℚ]ℚ where
  toFun:=Prod.fst
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

/-- Actual multiplication in the p-chart (p,n,v,w,b,z).
The only nonzero unordered products of basis vectors are
p²=p, pn=v, n²=w, pw=b, pb=z, nv=−b. -/
def product(x y:V):V:=
  (x.1*y.1,0,![x.1*y.2.1+y.1*x.2.1,x.2.1*y.2.1,
    x.1*y.2.2 1+y.1*x.2.2 1-x.2.1*y.2.2 0-y.2.1*x.2.2 0,
    x.1*y.2.2 2+y.1*x.2.2 2])

theorem product_add_right(x y z:V):product x (y+z)=product x y+product x z:=by
  apply Prod.ext
  · simp [product,mul_add]
  · apply Prod.ext
    · simp [product]
    · funext i;fin_cases i <;> simp [product,Pi.add_apply] <;> ring

theorem product_smul_right(c:ℚ)(x y:V):product x (c • y)=c • product x y:=by
  apply Prod.ext
  · simp [product,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [product]
    · funext i;fin_cases i <;> simp [product,Pi.smul_apply,smul_eq_mul] <;> ring

theorem product_comm(x y:V):product x y=product y x:=by
  apply Prod.ext
  · simp [product,mul_comm]
  · apply Prod.ext
    · rfl
    · funext i;fin_cases i <;> simp [product] <;> ring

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

def p:V:=(1,0,0)
def n0:V:=(0,1,0)
def v:V:=(0,0,![1,0,0,0])
def w:V:=(0,0,![0,1,0,0])
def b:V:=(0,0,![0,0,1,0])
def z:V:=(0,0,![0,0,0,1])
def E:V:=p+n0

def S:Submodule ℚ V where
  carrier:={x|x.1=0 ∧ x.2.1=0}
  zero_mem':=⟨rfl,rfl⟩
  add_mem':=by rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩;simp [hx,hx',hy,hy']
  smul_mem':=by rintro c x ⟨hx,hx'⟩;simp [hx,hx']

theorem mem_S(x:V):x∈S↔x.1=0∧x.2.1=0:=Iff.rfl

theorem weight_E:weight E=1:=by norm_num [weight,E,p,n0]

theorem split:Split weight E n0 S:=by
  have hW:S≤LinearMap.ker weight:=by intro x hx;exact hx.1
  refine ⟨weight_E,rfl,hW,by intro h;exact one_ne_zero h.2,?_⟩
  apply le_antisymm
  · exact sup_le (Submodule.span_le.mpr (by intro x hx;rcases Set.mem_singleton_iff.mp hx with rfl; rfl)) hW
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

theorem basis_expand(x:V):x=x.1 • p+x.2.1 • n0+
    x.2.2 0 • v+x.2.2 1 • w+x.2.2 2 • b+x.2.2 3 • z:=by
  apply Prod.ext
  · simp [p,n0,v,w,b,z,smul_eq_mul]
  · apply Prod.ext
    · simp [p,n0,v,w,b,z,smul_eq_mul]
    · funext i;fin_cases i <;> simp [p,n0,v,w,b,z,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

def g:V:=-n0+(2:ℚ) • v+w
def h:V:=-v-w-b

theorem gen_defect:m E E-E=g:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,g,v,w]
  · apply Prod.ext
    · norm_num [m,product,E,p,n0,g,v,w]
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n0,g,v,w,Pi.add_apply,Pi.smul_apply,Pi.neg_apply]
theorem gen_mult:m E g=h:=by
  apply Prod.ext
  · norm_num [m,product,E,g,h,p,n0,v,w,b]
  · apply Prod.ext
    · norm_num [m,product,E,g,h,p,n0,v,w,b]
    · funext i;fin_cases i <;> norm_num [m,product,E,g,h,p,n0,v,w,b,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply]
theorem gen_gsq:m g g=w+(4:ℚ) • b:=by
  apply Prod.ext
  · norm_num [m,product,g,p,n0,v,w,b]
  · apply Prod.ext
    · norm_num [m,product,g,p,n0,v,w,b]
    · funext i;fin_cases i <;> norm_num [m,product,g,p,n0,v,w,b,Pi.add_apply,Pi.smul_apply,Pi.neg_apply]
theorem gen_gh:m g h=-b:=by
  apply Prod.ext
  · norm_num [m,product,g,h,p,n0,v,w,b]
  · apply Prod.ext
    · norm_num [m,product,g,h,p,n0,v,w,b]
    · funext i;fin_cases i <;> norm_num [m,product,g,h,p,n0,v,w,b,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply]
theorem gen_Eb:m E b=z:=by
  apply Prod.ext
  · norm_num [m,product,E,p,n0,b,z]
  · apply Prod.ext
    · norm_num [m,product,E,p,n0,b,z]
    · funext i;fin_cases i <;> norm_num [m,product,E,p,n0,b,z,Pi.add_apply]

theorem generated:OriginalGenerated m E:=by
  intro U he hm
  have hg:g∈U:=by rw [←gen_defect];exact U.sub_mem (hm E he E he) he
  have hh:h∈U:=by rw [←gen_mult];exact hm E he g hg
  have hb:b∈U:=by
    have hneg:=hm g hg h hh
    rw [gen_gh] at hneg
    simpa using U.neg_mem hneg
  have hw:w∈U:=by
    have hs:=hm g hg g hg
    rw [gen_gsq] at hs
    have ht:=U.sub_mem hs (U.smul_mem (4:ℚ) hb)
    simpa using ht
  have hv:v∈U:=by
    have hEq:v=-h-w-b:=by unfold h;abel
    rw [hEq]
    exact U.sub_mem (U.sub_mem (U.neg_mem hh) hw) hb
  have hn:n0∈U:=by
    have hEq:n0=(2:ℚ) • v+w-g:=by unfold g;abel
    rw [hEq]
    exact U.sub_mem (U.add_mem (U.smul_mem (2:ℚ) hv) hw) hg
  have hp:p∈U:=by
    have hEq:p=E-n0:=by unfold E;abel
    rw [hEq];exact U.sub_mem he hn
  have hz:z∈U:=by rw [←gen_Eb];exact hm E he b hb
  apply top_unique
  intro x _
  rw [basis_expand x]
  exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem
    (U.smul_mem _ hp) (U.smul_mem _ hn)) (U.smul_mem _ hv)) (U.smul_mem _ hw))
    (U.smul_mem _ hb)) (U.smul_mem _ hz)

/-- Homogeneous identity for every x, including weight zero.
No finite evaluation or root interpolation. -/
theorem principal_five(x:V):pp m x 4=weight x • pp m x 3:=by
  apply Prod.ext
  · simp [pp,m,product,weight,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [pp,m,product,weight,smul_eq_mul]
    · funext i;fin_cases i <;> simp [pp,m,product,weight,Pi.smul_apply,smul_eq_mul] <;> ring

theorem train_five:TrainAt m weight 4:=by
  refine ⟨fun i=>if i=3 then -1 else 0,?_⟩
  intro x
  rw [principal_five]
  norm_num [Finset.sum_range_succ] <;> module

theorem conditions:Conditions m weight E n0 S:=by
  refine ⟨split,product_comm,?_,?_,?_,?_,generated,⟨4,le_rfl,train_five⟩⟩
  · intro x y;rfl
  · intro x hx
    exact ⟨by simp [m,product,hx.1],rfl⟩
  · intro x hx y hy
    exact ⟨by simp [m,product,show x.1=0 from hx],rfl⟩
  · intro x hx y hy
    apply Prod.ext
    · simp [m,product,hx.1]
    · apply Prod.ext
      · rfl
      · funext i;fin_cases i <;> simp [m,product,hx.1,hx.2,hy.1,hy.2]

theorem p_idempotent:weight p=1 ∧ m p p=p:=by
  constructor
  · rfl
  · apply Prod.ext
    · norm_num [m,product,p]
    · apply Prod.ext
      · rfl
      · funext i;fin_cases i <;> norm_num [m,product,p]

/-- Original one-dimensional quotient multiplier is zero (E*n belongs to
the actual W). This is independent of the chosen quotient lift. -/
theorem zero_quotient:m E n0∈S:=by
  constructor
  · norm_num [m,product,E,p,n0]
  · rfl

theorem no_train_four:¬TrainAt m weight 3:=by
  rintro ⟨c,hc⟩
  have hE:=hc E
  have hz:=congrArg (fun x:V=>x.2.2 3) hE
  norm_num [pp,m,product,weight,E,p,n0,Finset.sum_range_succ,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at hz

theorem rank_exact:TrainAt m weight 4 ∧ ∀r<4,¬TrainAt m weight r:=by
  refine ⟨train_five,?_⟩
  intro r hr h
  have h3:r≤3:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h3
  apply no_train_four
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using h
  | succ k ih=>exact train_succ m weight ih

#print axioms principal_five
#print axioms conditions
#print axioms p_idempotent
#print axioms zero_quotient
#print axioms rank_exact
end Q0NativeWitness
