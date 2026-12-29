import RankFiveAmbientRank
import Mathlib.Tactic.Module
import Mathlib.Algebra.Module.LinearMap.End

namespace RankFiveGeneralBlock
open RankFiveAmbientRank
variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

structure Data (K U W : Type*) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] where
  a : U
  E : Module.End K U
  d : W
  C : U →ₗ[K] W
  μ : U →ₗ[K] U →ₗ[K] W
  B : Module.End K W
  A : U →ₗ[K] Module.End K W

abbrev Space (K U W : Type*) := K × (U × W)
def e : Space K U W := (1,0,0)
def weight : Space K U W →ₗ[K] K := 
  { toFun := Prod.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def D (d : Data K U W) (u : U) := d.B+d.A u
def α (d : Data K U W) (u : U) := d.a+(2:K) • d.E u-u
def baseY (d : Data K U W) (u : U) := d.d+(2:K) • d.C u+d.μ u u
def col (d : Data K U W) (u : U) (w : W) (v : U) := d.C v+d.μ u v+d.A v w
def defectY (d : Data K U W) (u : U) (w : W) :=
  baseY d u+(2:K) • D d u w-w
def defect (d : Data K U W) (u : U) (w : W) : U×W := (α d u,defectY d u w)
def step (d : Data K U W) (u : U) (w : W) (z : U×W) : U×W :=
  (d.E z.1,col d u w z.1+D d u z.2)

def formula (d : Data K U W) (x y : Space K U W) : Space K U W :=
  let t:=x.1; let s:=y.1; let u:=x.2.1; let v:=y.2.1
  let z:=x.2.2; let w:=y.2.2
  (t*s,(t*s) • d.a+t • d.E v+s • d.E u,
    (t*s) • d.d+t • d.C v+s • d.C u+t • d.B w+s • d.B z+
      d.μ u v+d.A u w+d.A v z)

def xone (u:U) (w:W) : Space K U W := (1,u,w)
def nIn : (U×W) →ₗ[K] Space K U W where
  toFun z := (0,z)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem table_baric (m : Mul K (Space K U W)) (d : Data K U W)
    (h : ∀x y,m x y=formula d x y) : Baric m weight := by
  intro x y
  rw [h]
  rfl

theorem initial_difference (m : Mul K (Space K U W)) (d : Data K U W)
    (h : ∀x y,m x y=formula d x y) (u : U) (w : W) :
    pp m (xone u w) 1-pp m (xone u w) 0=nIn (defect d u w) := by
  rw [pp_succ,pp_zero,h]
  ext
  · simp [formula,xone,nIn]
  · simp [formula,xone,nIn,defect,α] <;> module
  · simp [formula,xone,nIn,defect,defectY,D,baseY,smul_add,smul_smul] <;> module

theorem step_coordinates (m : Mul K (Space K U W)) (d : Data K U W)
    (h : ∀x y,m x y=formula d x y) (u : U) (w : W) (z : U×W) :
    m (xone u w) (nIn z)=nIn (step d u w z) := by
  rw [h]
  rcases z with ⟨v,t⟩
  ext
  · simp [formula,xone,nIn]
  · simp [formula,xone,nIn,step]
  · simp [formula,xone,nIn,step,col,D,smul_add,smul_smul] <;> module

def diffIter (d : Data K U W) (u : U) (w : W) : ℕ → U×W
  | 0 => defect d u w
  | i+1 => step d u w (diffIter d u w i)

theorem difference_coordinates (m : Mul K (Space K U W)) (d : Data K U W)
    (h : ∀x y,m x y=formula d x y) (u : U) (w : W) (i : ℕ) :
    pp m (xone u w) (i+1)-pp m (xone u w) i=nIn (diffIter d u w i) := by
  induction i with
  | zero => exact initial_difference m d h u w
  | succ i ih =>
    rw [←difference_step m (xone u w) i,ih,step_coordinates m d h]
    rfl

def CubicRelation (d : Data K U W) (q2 q1 q0 : K) : Prop :=
  ∀u w, diffIter d u w 3+q2 • diffIter d u w 2+
    q1 • diffIter d u w 1+q0 • diffIter d u w 0=0

theorem train_cubic_relation (m : Mul K (Space K U W))
    (d : Data K U W) (h : ∀x y,m x y=formula d x y)
    (hr : RankAtMostFive m weight) :
    ∃q2 q1 q0 : K,CubicRelation d q2 q1 q0 := by
  obtain ⟨q2,q1,q0,hrel⟩:=difference_relation m weight (table_baric m d h) e
    (by simp [weight,e]) (rank_pad m weight hr)
  refine ⟨q2,q1,q0,?_⟩
  intro u w
  have hx:=hrel (xone u w) (by simp [weight,xone])
  rw [difference_coordinates m d h u w 3,difference_coordinates m d h u w 2,
    difference_coordinates m d h u w 1,difference_coordinates m d h u w 0] at hx
  have hh:=congrArg Prod.snd hx
  simpa [nIn] using hh

/-- Exact difference of the four iterates at u+w and u. The C and μ
columns cancel; the surviving contribution is actual multiplication A. -/
theorem cubic_delta (d : Data K U W) (q2 q1 q0 : K)
    (h : CubicRelation d q2 q1 q0) (u:U) (w:W) :
    let T:=D d u; let a:=α d u; let z:=(2:K) • T w-w
    T (T (T z))+q2 • T (T z)+q1 • T z+q0 • z+
      T (T (d.A a w))+T (d.A (d.E a) w)+d.A (d.E (d.E a)) w+
      q2 • (T (d.A a w)+d.A (d.E a) w)+q1 • d.A a w=0 := by
  dsimp
  have h1:=congrArg Prod.snd (h u w)
  have h0:=congrArg Prod.snd (h u 0)
  have hh:=sub_eq_zero.mpr (h1.trans h0.symm)
  simp [diffIter,step,defect,defectY,col,map_add,map_sub,map_smul] at hh
  convert hh using 1 <;> simp only [map_add,map_sub,map_smul] <;> module
#print axioms initial_difference
#print axioms step_coordinates
#print axioms difference_coordinates
#print axioms train_cubic_relation
#print axioms cubic_delta
end RankFiveGeneralBlock
