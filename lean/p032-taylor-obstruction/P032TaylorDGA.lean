/-
  P032 candidate, UNCOMPILED. Concrete total Taylor DG algebra.  The four
  homological components are the actual modules used by DerivedNative.
  This definition uses the existing homogeneous differential/product formulas.
-/
module
public import P032FibreAlgebra
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring.Basic

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul

/-- Homological degrees 0,1,2,3 with parameters controlling the products. -/
def TaylorAlg {R : Type} (x y : R) := Total R

namespace TaylorAlg
variable {R : Type} [CommRing R] {x y z : R}
def coords (p : TaylorAlg x y) : Total R := p
def mk (r : R) (a b : Three R) (t : R) : TaylorAlg x y := ⟨r,a,b,t⟩

@[ext] theorem ext_coords {p q : TaylorAlg x y}
    (h0 : p.coords.zero=q.coords.zero) (h1 : p.coords.one=q.coords.one)
    (h2 : p.coords.two=q.coords.two) (h3 : p.coords.three=q.coords.three) : p=q :=
  Total.ext h0 h1 h2 h3

instance : Zero (TaylorAlg x y) := ⟨mk 0 0 0 0⟩
instance : One (TaylorAlg x y) := ⟨mk 1 0 0 0⟩
instance : Add (TaylorAlg x y) := ⟨fun p q =>
  mk (p.coords.zero+q.coords.zero) (p.coords.one+q.coords.one)
     (p.coords.two+q.coords.two) (p.coords.three+q.coords.three)⟩
instance : Neg (TaylorAlg x y) := ⟨fun p =>
  mk (-p.coords.zero) (-p.coords.one) (-p.coords.two) (-p.coords.three)⟩
instance : Mul (TaylorAlg x y) := ⟨fun p q => totalProductOver x y p.coords q.coords⟩

@[simp] theorem coords_mk (r : R) (a b : Three R) (t : R) :
    (mk (x:=x) (y:=y) r a b t).coords=⟨r,a,b,t⟩ := rfl
@[simp] theorem coords_zero : (0 : TaylorAlg x y).coords=⟨0,0,0,0⟩ := rfl
@[simp] theorem coords_one : (1 : TaylorAlg x y).coords=⟨1,0,0,0⟩ := rfl
@[simp] theorem coords_add (p q : TaylorAlg x y) :
    (p+q).coords=⟨p.coords.zero+q.coords.zero,p.coords.one+q.coords.one,
      p.coords.two+q.coords.two,p.coords.three+q.coords.three⟩ := rfl
@[simp] theorem coords_neg (p : TaylorAlg x y) :
    (-p).coords=⟨-p.coords.zero,-p.coords.one,-p.coords.two,-p.coords.three⟩ := rfl
@[simp] theorem coords_mul (p q : TaylorAlg x y) :
    (p*q).coords=totalProductOver x y p.coords q.coords := rfl

instance : Ring (TaylorAlg x y) := Ring.ofMinimalAxioms
  (fun a b c => by ext <;> simp <;> ring1)
  (fun a => by ext <;> simp)
  (fun a => by ext <;> simp)
  (fun a b c => by
    ext <;> simp [totalProductOver,mul₁₁,mul₁₂,smul_eq_mul] <;> ring1)
  (fun a => by ext <;> simp [totalProductOver,mul₁₁,mul₁₂])
  (fun a => by ext <;> simp [totalProductOver,mul₁₁,mul₁₂])
  (fun a b c => by
    ext <;> simp [totalProductOver,mul₁₁,mul₁₂,smul_eq_mul] <;> ring1)
  (fun a b c => by
    ext <;> simp [totalProductOver,mul₁₁,mul₁₂,smul_eq_mul] <;> ring1)

def scalarIn : R →+* TaylorAlg x y where
  toFun r := mk r 0 0 0
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := by ext <;> simp [totalProductOver,mul₁₁,mul₁₂]
  map_add' a b := by ext <;> simp

@[simp] theorem scalarIn_apply (r : R) : scalarIn (x:=x) (y:=y) r = mk r 0 0 0 := rfl

instance : Algebra R (TaylorAlg x y) :=
  RingHom.toAlgebra' scalarIn (fun r a => by
    ext <;> simp [totalProductOver,mul₁₁,mul₁₂] <;> ring1)

@[simp] theorem coords_smul (r : R) (p : TaylorAlg x y) :
    (r • p).coords=
      ⟨r*p.coords.zero,r•p.coords.one,r•p.coords.two,r*p.coords.three⟩ := by
  change (scalarIn r*p).coords=_
  simp [totalProductOver,mul₁₁,mul₁₂]

/-- Total differential, lowering homological degree by one. -/
def differential (z : R) : TaylorAlg x y →ₗ[R] TaylorAlg x y where
  toFun p := mk (D₁ x y z p.coords.one) (D₂ x y z p.coords.two)
    (D₃ x y z p.coords.three) 0
  map_add' p q := by
    ext <;> simp [coords_mk,D₁,D₂,D₃] <;> ring1
  map_smul' r p := by
    ext <;> simp [coords_mk,D₁,D₂,D₃,smul_eq_mul] <;> ring1

def sign (p : TaylorAlg x y) : TaylorAlg x y :=
  mk p.coords.zero (-p.coords.one) p.coords.two (-p.coords.three)

theorem differential_square (p : TaylorAlg x y) :
    differential z (differential z p)=0 := by
  apply ext_coords
  · exact D₁_D₂ x y z _
  · exact D₂_D₃ x y z _
  · simp [differential,D₃]
  · rfl

/-- All homogeneous Leibniz rules in a single total-coordinate identity. -/
theorem graded_leibniz (p q : TaylorAlg x y) :
    differential z (p*q)=differential z p*q+sign p*differential z q := by
  ext <;>
    simp [differential,sign,totalProductOver,mul₁₁,mul₁₂,D₁,D₂,D₃,
      smul_eq_mul] <;> ring1

def degree (n : ℕ) (p : TaylorAlg x y) : Prop :=
  (n≠0 → p.coords.zero=0) ∧ (n≠1 → p.coords.one=0) ∧
  (n≠2 → p.coords.two=0) ∧ (n≠3 → p.coords.three=0)

theorem degree_split (p : TaylorAlg x y) :
    p=mk p.coords.zero 0 0 0+mk 0 p.coords.one 0 0+
       mk 0 0 p.coords.two 0+mk 0 0 0 p.coords.three := by ext <;> simp

theorem degree_above_three {n : ℕ} {p : TaylorAlg x y}
    (hn : 3<n) (h : degree n p) : p=0 := by
  exact ext_coords (h.1 (by omega)) (h.2.1 (by omega))
    (h.2.2.1 (by omega)) (h.2.2.2 (by omega))

theorem degree_product {m n : ℕ} {p q : TaylorAlg x y}
    (hp : degree m p) (hq : degree n q) : degree (m+n) (p*q) := by
  by_cases hm : 3<m
  · simp [degree_above_three hm hp,degree]
  by_cases hn : 3<n
  · simp [degree_above_three hn hq,degree]
  have hm' : m≤3 := by omega
  have hn' : n≤3 := by omega
  interval_cases m <;> interval_cases n <;>
    simp_all [degree,totalProductOver,mul₁₁,mul₁₂]

theorem differential_degree {n : ℕ} {p : TaylorAlg x y}
    (hp : degree (n+1) p) : degree n (differential z p) := by
  by_cases hn : 2<n
  · rw [degree_above_three (by omega) hp,map_zero]
    simp [degree]
  have hn' : n≤2 := by omega
  interval_cases n <;> simp_all [degree,differential,D₁,D₂,D₃]

theorem homogeneous_sign {n : ℕ} {p : TaylorAlg x y} (hp : degree n p) :
    sign p = ((-1 : R)^n) • p := by
  by_cases hn : 3<n
  · simp [degree_above_three hn hp,sign]; rfl
  have hn' : n≤3 := by omega
  interval_cases n <;> ext <;>
    simp_all [degree,sign,coords_smul,smul_eq_mul] <;> ring1

theorem differential_zero_degree_zero {p : TaylorAlg x y} (hp : degree 0 p) :
    differential z p=0 := by
  have h1 := hp.2.1 (by decide)
  have h2 := hp.2.2.1 (by decide)
  have h3 := hp.2.2.2 (by decide)
  ext <;> simp [differential,h1,h2,h3,D₁,D₂,D₃]

/-- The algebraic and differential parts of the actual augmentation. -/
def rationalAug : TaylorAlg (Origin.Xloc 0) (Origin.Xloc 1) →+* Origin.Target where
  toFun p := Origin.quotient p.coords.zero
  map_zero' := map_zero _
  map_one' := map_one _
  map_add' p q := map_add _ _ _
  map_mul' p q := map_mul _ _ _

theorem rationalAug_d_zero (p : TaylorAlg (Origin.Xloc 0) (Origin.Xloc 1)) :
    rationalAug (differential (Origin.Xloc 2) p)=0 :=
  (Origin.exact₀ _).mpr ⟨p.coords.one,rfl⟩

/-- The actual scalar reduction of the total Taylor algebra is a ring map. -/
def residueAlg {k : Type} [Field k] (π : R →+* k)
    (hx : π x=0) (hy : π y=0) : TaylorAlg x y →+* H k where
  toFun p := toWeight (totalReduce π p.coords)
  map_zero' := by ext i <;> first | fin_cases i <;> simp [toWeight,totalReduce,reduce] | simp [toWeight,totalReduce,reduce]
  map_one' := by ext i <;> first | fin_cases i <;> simp [toWeight,totalReduce,reduce] | simp [toWeight,totalReduce,reduce]
  map_add' p q := by ext i <;> first
    | fin_cases i <;> simp [toWeight,totalReduce,reduce]
    | simp [toWeight,totalReduce,reduce]
  map_mul' p q := by
    change toWeight (totalReduce π (totalProductOver x y p.coords q.coords)) =
      toWeight (totalReduce π p.coords)*toWeight (totalReduce π q.coords)
    rw [reduce_product π hx hy,weight_product]

theorem fibre_d_zero {k : Type} [Field k] (π : R →+* k)
    (hx : π x=0) (hy : π y=0) (hz : π z=0) (p : TaylorAlg x y) :
    residueAlg π hx hy (differential z p)=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := minimal π x y z hx hy hz
  ext i <;> first
    | fin_cases i <;> simp [residueAlg,toWeight,totalReduce,differential,reduce,D₁,D₂,D₃,hx,hy,hz]
    | simp [residueAlg,toWeight,totalReduce,differential,reduce,D₁,D₂,D₃,hx,hy,hz]

end TaylorAlg
end P032Taylor.FibreKoszul
