import P10SharpQuotientProjection

noncomputable section
namespace P10SharpQuotient
open Q0Native
open scoped BigOperators
def push(P:W12→ₗ[ℚ]W9):V12→ₗ[ℚ]V9 where
  toFun x:=(x.1,x.2.1,P x.2.2)
  map_add' x y:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact map_add P _ _
  map_smul' c x:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact map_smul P _ _
def pull(Q:W9→ₗ[ℚ]W12):V9→ₗ[ℚ]V12 where
  toFun x:=(x.1,x.2.1,Q x.2.2)
  map_add' x y:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact map_add Q _ _
  map_smul' c x:=by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact map_smul Q _ _

abbrev m12:Mul ℚ V12:=P10SharpField.m (1:ℚ)
def mVia(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12):Mul ℚ V9 where
  toFun x:=(push P).comp ((m12 (pull Q x)).comp (pull Q))
  map_add' x y:=by
    apply LinearMap.ext
    intro z
    change push P (m12 (pull Q (x+y)) (pull Q z))=push P (m12 (pull Q x) (pull Q z))+push P (m12 (pull Q y) (pull Q z))
    simp only [map_add,LinearMap.add_apply]
  map_smul' c x:=by
    apply LinearMap.ext
    intro y
    change push P (m12 (pull Q (c • x)) (pull Q y))=c • push P (m12 (pull Q x) (pull Q y))
    simp only [map_smul,LinearMap.smul_apply]

def productTail(a u b v:ℚ)(x y:W12):W12:=
  a • P10SharpField.T 1 y+b • P10SharpField.T 1 x+
    (a*v+b*u) • P10SharpField.v+(u*v) • P10SharpField.w+
    ((1:ℚ)*u) • P10SharpField.A y+((1:ℚ)*v) • P10SharpField.A x

theorem projected_tail(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12)
    (hT:∀z,P (P10SharpField.T 1 z)=P (P10SharpField.T 1 (Q (P z))))
    (hA:∀z,P (P10SharpField.A z)=P (P10SharpField.A (Q (P z))))
    (a u b v:ℚ)(x y:W12):
    P (productTail a u b v x y)=P (productTail a u b v (Q (P x)) (Q (P y))):=by
  unfold productTail
  simp only [map_add,map_smul]
  rw [←hT y,←hT x,←hA y,←hA x]

theorem push_m12_formula(P:W12→ₗ[ℚ]W9)(x y:V12):
    push P (m12 x y)=(x.1*y.1,P10SharpField.eps 1*(x.1*y.2.1+y.1*x.2.1),
      P (productTail x.1 x.2.1 y.1 y.2.1 x.2.2 y.2.2)):=rfl

theorem mVia_apply(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12)(x y:V9):
    mVia P Q x y=push P (m12 (pull Q x) (pull Q y)):=rfl

theorem pull_push_fst(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12)(x:V12):
    (pull Q (push P x)).1=x.1:=rfl
theorem pull_push_sndfst(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12)(x:V12):
    (pull Q (push P x)).2.1=x.2.1:=rfl
theorem pull_push_sndsnd(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12)(x:V12):
    (pull Q (push P x)).2.2=Q (P x.2.2):=rfl

theorem abstract_mul(P:W12→ₗ[ℚ]W9)(Q:W9→ₗ[ℚ]W12)
    (hT:∀z,P (P10SharpField.T 1 z)=P (P10SharpField.T 1 (Q (P z))))
    (hA:∀z,P (P10SharpField.A z)=P (P10SharpField.A (Q (P z))))
    (x y:V12):push P (m12 x y)=mVia P Q (push P x) (push P y):=by
  rw [mVia_apply,push_m12_formula,push_m12_formula]
  simp only [pull_push_fst,pull_push_sndfst,pull_push_sndsnd]
  exact congrArg (fun t:W9=>(x.1*y.1,P10SharpField.eps 1*(x.1*y.2.1+y.1*x.2.1),t))
    (projected_tail P Q hT hA x.1 x.2.1 y.1 y.2.1 x.2.2 y.2.2)

def f:V12→ₗ[ℚ]V9:=push proj
def g:V9→ₗ[ℚ]V12:=pull sect
def m9:Mul ℚ V9:=mVia proj sect

theorem f_g(y:V9):f (g y)=y:=by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact proj_sect _
theorem f_surjective:Function.Surjective f:=fun y=>⟨g y,f_g y⟩

theorem f_mul(x y:V12):f (m12 x y)=m9 (f x) (f y):=
  abstract_mul proj sect proj_T proj_A x y

def weight9:V9→ₗ[ℚ]ℚ where
  toFun:=Prod.fst
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
abbrev weight12:V12→ₗ[ℚ]ℚ:=P10SharpField.weight
abbrev E12:V12:=P10SharpField.E
abbrev n12:V12:=P10SharpField.n0
abbrev p12:V12:=P10SharpField.p
abbrev S12:Submodule ℚ V12:=P10SharpField.S
def E9:V9:=f E12
def n9:V9:=f n12
def p9:V9:=f p12
def S9:Submodule ℚ V9:=S12.map f

theorem f_weight(x:V12):weight12 x=weight9 (f x):=rfl
theorem n9_not:n9∉S9:=by
  intro h
  obtain ⟨x,hx,he⟩:=Submodule.mem_map.mp h
  have hz:=congrArg (fun y:V9=>y.2.1) he
  change x.2.1=1 at hz
  change x.1=0∧x.2.1=0 at hx
  rw [hx.2] at hz
  exact zero_ne_one hz

#print axioms f_mul
end P10SharpQuotient
