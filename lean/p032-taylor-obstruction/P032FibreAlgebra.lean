/-
  P032 candidate, UNCOMPILED. Explicit residue algebra of the Taylor DGA.
  No assumption of a Koszul presentation. The new multiplication below is
  the actual specialization of the old homogeneous product formulas.
-/
module
public import P032Bridge
public import P032Fibre
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul

@[ext] structure H (k : Type) where
  scalar : k
  letters : Fin 6 → k
  top : k

namespace H
variable {k : Type} [Field k]
instance : Zero (H k) := ⟨⟨0,0,0⟩⟩
instance : One (H k) := ⟨⟨1,0,0⟩⟩
instance : Add (H k) := ⟨fun x y => ⟨x.scalar+y.scalar,x.letters+y.letters,x.top+y.top⟩⟩
instance : Neg (H k) := ⟨fun x => ⟨-x.scalar,-x.letters,-x.top⟩⟩
instance : Mul (H k) := ⟨fun x y =>
  ⟨x.scalar*y.scalar,
   fun i => x.scalar*y.letters i+y.scalar*x.letters i,
   x.scalar*y.top+y.scalar*x.top+x.letters 0*y.letters 1-x.letters 1*y.letters 0⟩⟩

@[simp] theorem zero_scalar : (0 : H k).scalar = 0 := rfl
@[simp] theorem zero_letters (i : Fin 6) : (0 : H k).letters i = 0 := rfl
@[simp] theorem zero_top : (0 : H k).top = 0 := rfl
@[simp] theorem one_scalar : (1 : H k).scalar = 1 := rfl
@[simp] theorem one_letters (i : Fin 6) : (1 : H k).letters i = 0 := rfl
@[simp] theorem one_top : (1 : H k).top = 0 := rfl
@[simp] theorem add_scalar (x y : H k) : (x+y).scalar = x.scalar+y.scalar := rfl
@[simp] theorem add_letters (x y : H k) (i : Fin 6) :
    (x+y).letters i = x.letters i+y.letters i := rfl
@[simp] theorem add_top (x y : H k) : (x+y).top = x.top+y.top := rfl
@[simp] theorem neg_scalar (x : H k) : (-x).scalar = -x.scalar := rfl
@[simp] theorem neg_letters (x : H k) (i : Fin 6) : (-x).letters i = -x.letters i := rfl
@[simp] theorem neg_top (x : H k) : (-x).top = -x.top := rfl
@[simp] theorem mul_scalar (x y : H k) : (x*y).scalar = x.scalar*y.scalar := rfl
@[simp] theorem mul_letters (x y : H k) (i : Fin 6) :
    (x*y).letters i = x.scalar*y.letters i+y.scalar*x.letters i := rfl
@[simp] theorem mul_top (x y : H k) :
    (x*y).top = x.scalar*y.top+y.scalar*x.top+x.letters 0*y.letters 1-x.letters 1*y.letters 0 := rfl

instance : Ring (H k) := Ring.ofMinimalAxioms
  (fun x y z => by ext i <;> simp <;> ring1)
  (fun x => by ext i <;> simp)
  (fun x => by ext i <;> simp)
  (fun x y z => by ext i <;> simp <;> ring1)
  (fun x => by ext i <;> simp)
  (fun x => by ext i <;> simp)
  (fun x y z => by ext i <;> simp <;> ring1)
  (fun x y z => by ext i <;> simp <;> ring1)

def scalarIn : k →+* H k where
  toFun r := ⟨r,0,0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' r s := by ext i <;> simp
  map_mul' r s := by ext i <;> simp

instance : Algebra k (H k) :=
  RingHom.toAlgebra' scalarIn (fun r x => by ext i <;> simp [scalarIn] <;> ring1)

def aug : H k →+* k where
  toFun := H.scalar
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem scalarIn_scalar (r : k) : (scalarIn r).scalar = r := rfl
@[simp] theorem scalarIn_letters (r : k) (i : Fin 6) : (scalarIn r).letters i = 0 := rfl
@[simp] theorem scalarIn_top (r : k) : (scalarIn r).top = 0 := rfl
@[simp] theorem aug_apply (x : H k) : aug x = x.scalar := rfl

@[simp] theorem smul_scalar (r : k) (x : H k) : (r•x).scalar=r*x.scalar := by
  change (scalarIn r*x).scalar=_
  simp
@[simp] theorem smul_letters (r : k) (x : H k) (i : Fin 6) :
    (r•x).letters i=r*x.letters i := by
  change (scalarIn r*x).letters i=_
  simp
@[simp] theorem smul_top (r : k) (x : H k) : (r•x).top=r*x.top := by
  change (scalarIn r*x).top=_
  simp

def wt0 (r : k) : H k := ⟨r,0,0⟩
def wt1 (v : Fin 6 → k) : H k := ⟨0,v,0⟩
def wt2 (t : k) : H k := ⟨0,0,t⟩
def homogeneous (w : ℕ) (x : H k) : Prop :=
  (w ≠ 0 → x.scalar=0) ∧ (w ≠ 1 → x.letters=0) ∧ (w ≠ 2 → x.top=0)

theorem weight_decompose (x : H k) :
    x = wt0 x.scalar + wt1 x.letters + wt2 x.top := by ext i <;> simp [wt0,wt1,wt2]

theorem weight0_iff (x : H k) : homogeneous 0 x ↔ x=wt0 x.scalar := by
  constructor
  · intro h
    ext i
    · rfl
    · change x.letters i=0
      rw [h.2.1 (by decide)]
      rfl
    · exact h.2.2 (by decide)
  · intro h
    rw [h]
    simp [homogeneous,wt0]

theorem homogeneous_mul {m n : ℕ} {x y : H k}
    (hx : homogeneous m x) (hy : homogeneous n y) : homogeneous (m+n) (x*y) := by
  obtain ⟨hx0,hx1,hx2⟩ := hx
  obtain ⟨hy0,hy1,hy2⟩ := hy
  refine ⟨?_,?_,?_⟩
  · intro hn
    rcases Nat.eq_zero_or_pos m with hm|hm
    · have hk : n ≠ 0 := by omega
      simp [hy0 hk]
    · simp [hx0 (by omega)]
  · intro hn
    funext i
    by_cases hm : m=0
    · have hny : n≠1 := by omega
      simp [hx1 (by omega),hy1 hny]
    · by_cases hk : n=0
      · have hmx : m≠1 := by omega
        simp [hx0 hm,hx1 hmx]
      · simp [hx0 hm,hy0 hk]
  · intro hn
    by_cases hm : m=0
    · have hny : n≠2 := by omega
      simp [hx1 (by omega),hx2 (by omega),hy2 hny]
    · by_cases hk : n=0
      · have hmx : m≠2 := by omega
        simp [hy1 (by omega),hy2 (by omega),hx2 hmx]
      · by_cases hm1 : m=1
        · have hn1 : n≠1 := by omega
          simp [hx0 hm,hy0 hk,hy1 hn1]
        · simp [hx0 hm,hy0 hk,hx1 hm1]
end H

/-- Total coefficient space in homological degrees zero, one, two, three. -/
@[ext] structure Total (k : Type) where
  zero : k
  one : Three k
  two : Three k
  three : k

variable {k : Type} [Field k]

def totalProduct (x y : k) (p q : Total k) : Total k :=
  ⟨p.zero*q.zero,
    p.zero • q.one+q.zero • p.one,
    p.zero • q.two+q.zero • p.two+mul₁₁ x y p.one q.one,
    p.zero*q.three+q.zero*p.three+mul₁₂ x y p.one q.two+mul₁₂ x y q.one p.two⟩

def toWeight (p : Total k) : H k :=
  ⟨p.zero,![p.one.1,p.one.2.1,p.one.2.2,p.two.2.1,p.two.2.2,p.three],p.two.1⟩

def fromWeight (p : H k) : Total k :=
  ⟨p.scalar,(p.letters 0,p.letters 1,p.letters 2),
     (p.top,p.letters 3,p.letters 4),p.letters 5⟩

theorem from_to_weight (p : Total k) : fromWeight (toWeight p)=p := by
  cases p
  simp [toWeight,fromWeight]

theorem to_from_weight (p : H k) : toWeight (fromWeight p)=p := by
  ext i
  · rfl
  · fin_cases i <;> rfl
  · rfl

/-- The actual reduced multiplication in all degrees, not just the nonzero product. -/
theorem weight_product (p q : Total k) :
    toWeight (totalProduct 0 0 p q)=toWeight p * toWeight q := by
  ext i
  · rfl
  · fin_cases i <;> simp [toWeight,totalProduct,mul₁₁,mul₁₂,smul_eq_mul]
  · simp [toWeight,totalProduct,mul₁₁,smul_eq_mul]
    ring1

/-- Coefficient reduction is defined for the actual Taylor vector coordinates. -/
def totalReduce {R : Type} [CommRing R] (π : R →+* k)
    (p : Total R) : Total k := ⟨π p.zero, reduce π p.one, reduce π p.two, π p.three⟩

/-- Raw scalar extension multiplication formula. This does not assert a tensor
    equivalence or derived category statement by itself. -/
def totalProductOver {R : Type} [CommRing R] (x y : R) (p q : Total R) : Total R :=
  ⟨p.zero*q.zero,
    p.zero • q.one+q.zero • p.one,
    p.zero • q.two+q.zero • p.two+mul₁₁ x y p.one q.one,
    p.zero*q.three+q.zero*p.three+mul₁₂ x y p.one q.two+mul₁₂ x y q.one p.two⟩

theorem reduce_product {R : Type} [CommRing R] (π : R →+* k)
    {x y : R} (hx : π x=0) (hy : π y=0) (p q : Total R) :
    totalReduce π (totalProductOver x y p q) =
      totalProduct 0 0 (totalReduce π p) (totalReduce π q) := by
  ext <;> simp [totalReduce,totalProductOver,totalProduct,reduce,mul₁₁,mul₁₂,
    smul_eq_mul,map_mul,map_add,map_sub,hx,hy] <;> ring1

end P032Taylor.FibreKoszul
