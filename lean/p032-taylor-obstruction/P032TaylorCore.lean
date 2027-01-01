/-
  P032. Explicit Taylor differential, the fibre product obstruction, and
  the syzygy obstruction. No axiom about choosing a canonical basis.
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Tactic.Ring.Basic

@[expose] public section
noncomputable section
namespace P032Taylor

/-- The divisibility properties of the three parameters that we will actually use. -/
structure Regular {R : Type} [CommRing R] (x y z : R) : Prop where
  xne : x ≠ 0
  yne : y ≠ 0
  modX : ∀ a b : R, y*b = x*a → ∃ t, b=x*t
  modXY : ∀ a b c : R, z*c = x*a+y*b → ∃ u v, c=x*u+y*v

abbrev Three (R : Type) := R × R × R

section Calculations

variable {R : Type} [CommRing R] {x y z : R}

def D₁ (x y z : R) (u : Three R) : R :=
  x^2*u.1 + y^2*u.2.1 + x*y*z*u.2.2

def D₂ (x y z : R) (u : Three R) : Three R :=
  (-y^2*u.1 - y*z*u.2.1, x^2*u.1 - x*z*u.2.2, x*u.2.1+y*u.2.2)

def D₃ (x y z : R) (t : R) : Three R := (z*t, -(y*t), x*t)

theorem D₁_D₂ (x y z : R) (u : Three R) : D₁ x y z (D₂ x y z u) = 0 := by
  simp only [D₁, D₂]
  ring1

theorem D₂_D₃ (x y z t : R) : D₂ x y z (D₃ x y z t) = 0 := by
  apply Prod.ext
  · change -y^2*(z*t)-y*z*(-(y*t))=0
    ring1
  apply Prod.ext
  · change x^2*(z*t)-x*z*(x*t)=0
    ring1
  · change x*(-(y*t))+y*(x*t)=0
    ring1

variable [IsDomain R]

theorem syzygy (h : Regular x y z) {a b : R} (e : x*a+y*b=0) :
    ∃ t, a= -(y*t) ∧ b=x*t := by
  obtain ⟨t, rfl⟩ := h.modX (-a) b (by
    calc y*b = -(x*a) := (neg_eq_of_add_eq_zero_right e).symm
         _ = _ := by ring1)
  exact ⟨t, mul_left_cancel₀ h.xne (by
    calc x*a = -(y*(x*t)) := (neg_eq_of_add_eq_zero_left e).symm
         _ = _ := by ring1), rfl⟩

theorem exact₁ (h : Regular x y z) (u : Three R) :
    D₁ x y z u = 0 ↔ ∃ w, D₂ x y z w = u := by
  constructor
  · rintro e
    rcases u with ⟨a,b,c⟩
    change x^2*a+y^2*b+x*y*z*c=0 at e
    obtain ⟨b', rfl⟩ := h.modX (-(x*a+y*z*c)) (y*b) (by
      calc y*(y*b) = (x^2*a+y^2*b+x*y*z*c)+x*(-(x*a+y*z*c)) := by ring1
           _ = _ := by rw [e, zero_add]) |>.elim (fun t ht => h.modX t b ht)
    have e' : x*a+y*(y*b'+z*c)=0 := mul_left_cancel₀ h.xne (by
      calc x*(x*a+y*(y*b'+z*c)) = x^2*a+y^2*(x*b')+x*y*z*c := by ring1
           _ = _ := by rw [e, mul_zero])
    obtain ⟨t, ha, ht⟩ := syzygy h e'
    obtain ⟨v,w,rfl⟩ := h.modXY t (-b') c (by rw [← ht]; ring1)
    obtain ⟨s,hs,hb⟩ := syzygy h (a:=z*v-t) (b:=b'+z*w) (by
      calc x*(z*v-t)+y*(b'+z*w) = (y*b'+z*(x*v+y*w))-x*t := by ring1
           _ = 0 := by rw [ht, sub_self])
    refine ⟨(s,v,w), ?_⟩
    apply Prod.ext
    · change -y^2*s-y*z*v=a
      rw [ha, show t=z*v+y*s from by
        calc t = z*v-(z*v-t) := by ring1
             _ = _ := by rw [hs]; ring1]
      ring1
    apply Prod.ext
    · change x^2*s-x*z*w=x*b'
      rw [show b'=x*s-z*w from by rw [← hb]; ring1]
      ring1
    · rfl
  · rintro ⟨w,rfl⟩
    exact D₁_D₂ _ _ _ _

theorem exact₂ (h : Regular x y z) (u : Three R) :
    D₂ x y z u = 0 ↔ ∃ t, D₃ x y z t = u := by
  constructor
  · intro e
    rcases u with ⟨a,b,c⟩
    have f : x*b+y*c=0 := congrArg (fun v : Three R => v.2.2) e
    obtain ⟨t,rfl,rfl⟩ := syzygy h f
    have g : x^2*a-x*z*(x*t)=0 := congrArg (fun v : Three R => v.2.1) e
    have ha : a=z*t := mul_left_cancel₀ (pow_ne_zero 2 h.xne) (by
      calc x^2*a = x*z*(x*t) := sub_eq_zero.mp g
           _ = _ := by ring1)
    exact ⟨t,by rw [ha]; rfl⟩
  · rintro ⟨t,rfl⟩
    exact D₂_D₃ _ _ _ _

theorem exact₃ (h : Regular x y z) : Function.Injective (D₃ x y z) :=
  fun _ _ e => mul_left_cancel₀ h.xne (congrArg (fun v : Three R => v.2.2) e)

end Calculations

section Products
variable {R : Type} [CommRing R]

/-- Multiplication in homological degrees (1,1), in columns 12,13,23. -/
def mul₁₁ (x y : R) (u v : Three R) : Three R :=
  (u.1*v.2.1 - u.2.1*v.1,
    x*(u.1*v.2.2-u.2.2*v.1),
    y*(u.2.1*v.2.2-u.2.2*v.2.1))

/-- Multiplication in degrees (1,2). In degrees (2,1) use the same map in reverse. -/
def mul₁₂ (x y : R) (u v : Three R) : R :=
  x*u.1*v.2.2 - y*u.2.1*v.2.1 + x*y*u.2.2*v.1

theorem alternating (x y : R) (a : Three R) : mul₁₁ x y a a = 0 := by
  simp [mul₁₁,mul_comm]

theorem skew (x y : R) (a b : Three R) : mul₁₁ x y a b = -mul₁₁ x y b a := by
  apply Prod.ext
  · simp only [mul₁₁, Prod.fst_neg]; ring1
  apply Prod.ext <;> simp only [mul₁₁, Prod.snd_neg, Prod.fst_neg] <;> ring1

theorem associative (x y : R) (a b c : Three R) :
    mul₁₂ x y c (mul₁₁ x y a b) = mul₁₂ x y a (mul₁₁ x y b c) := by
  simp only [mul₁₁, mul₁₂]
  ring1

theorem leibniz₁₁ (x y z : R) (a b : Three R) :
    D₂ x y z (mul₁₁ x y a b) = D₁ x y z a • b - D₁ x y z b • a := by
  apply Prod.ext
  · simp only [D₁,D₂,mul₁₁,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]; ring1
  apply Prod.ext <;>
    simp only [D₁,D₂,mul₁₁,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    ring1

theorem leibniz₁₂ (x y z : R) (a b : Three R) :
    D₃ x y z (mul₁₂ x y a b) = D₁ x y z a • b - mul₁₁ x y a (D₂ x y z b) := by
  apply Prod.ext
  · simp only [D₁,D₂,D₃,mul₁₁,mul₁₂,Prod.fst_sub,Prod.smul_fst,smul_eq_mul]; ring1
  apply Prod.ext <;>
    simp only [D₁,D₂,D₃,mul₁₁,mul₁₂,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    ring1

theorem leibniz₁₃ (x y z : R) (a : Three R) (t : R) :
    D₁ x y z a * t - mul₁₂ x y a (D₃ x y z t) = 0 := by
  simp only [D₁,D₃,mul₁₂]
  ring1

theorem leibniz₂₂ (x y z : R) (a b : Three R) :
    mul₁₂ x y (D₂ x y z a) b + mul₁₂ x y (D₂ x y z b) a = 0 := by
  simp only [D₂,mul₁₂]
  ring1

variable {k : Type} [CommRing k] (π : R →+* k)
def reduce (v : Three R) : Three k := (π v.1,π v.2.1,π v.2.2)

theorem minimal (x y z : R) (hx : π x = 0) (hy : π y = 0) (hz : π z = 0) :
    (∀ a, π (D₁ x y z a)=0) ∧ (∀ b, reduce π (D₂ x y z b)=0) ∧
    (∀ t, reduce π (D₃ x y z t)=0) := by
  simp [D₁,D₂,D₃,reduce,hx,hy,hz]

theorem fibre₁₁ (x y : R) (hx : π x = 0) (hy : π y = 0) (u v : Three R) :
    reduce π (mul₁₁ x y u v) =
    (π u.1 * π v.2.1 - π u.2.1 * π v.1,0,0) := by
  simp [mul₁₁,reduce,hx,hy]

theorem fibre₁₂ (x y : R) (hx : π x = 0) (hy : π y = 0) (u v : Three R) :
    π (mul₁₂ x y u v) = 0 := by
  simp [mul₁₂,hx,hy]

end Products


section Obstruction
variable {R k : Type} [CommRing R] [Field k]
variable {x y z : R}

def e₁ (R : Type) [CommRing R] : Three R := (1,0,0)
def e₂ (R : Type) [CommRing R] : Three R := (0,1,0)
def e₃ (R : Type) [CommRing R] : Three R := (0,0,1)

theorem first_product (x y : R) : mul₁₁ x y (e₁ R) (e₂ R) = e₁ R := by
  simp [mul₁₁,e₁,e₂]

theorem top_expansion (x y z t : R) : D₃ x y z t =
    (z*t) • e₁ R + (-(y*t)) • e₂ R + (x*t) • e₃ R := by
  simp [D₃,e₁,e₂,e₃,Prod.smul_mk,Prod.mk_add_mk]

/-- An arbitrary scalar row killing the top column at t has first coefficient
annihilated by the residue of t. This permits nonhomogeneous local coefficients. -/
theorem row_obstruction (h : Regular x y z) (π : R →+* k)
    (hx : π x = 0) (hy : π y = 0)
    (l : Three R →ₗ[R] R) {t : R} (kill : l (D₃ x y z t) = 0) :
    π t * π (l (e₁ R)) = 0 := by
  rw [top_expansion,map_add,map_add,map_smul,map_smul,map_smul] at kill
  simp only [smul_eq_mul] at kill
  obtain ⟨u,v,eq⟩ := h.modXY (-(t*l (e₃ R))) (t*l (e₂ R)) (t*l (e₁ R)) (by
    calc z*(t*l (e₁ R)) =
        (z*t*l (e₁ R) + -(y*t)*l (e₂ R) + x*t*l (e₃ R)) +
          (x*(-(t*l (e₃ R)))+y*(t*l (e₂ R))) := by ring1
         _ = _ := by rw [kill,zero_add])
  rw [← map_mul,eq,map_add,map_mul,map_mul,hx,hy,zero_mul,zero_mul,add_zero]

/-- The degree-three decomposable subspace of the fibre.
The reversed products coincide, as the other degree is even. -/
def products₃ (π : R →+* k) (x y : R) : Submodule k k :=
  Submodule.span k (Set.range (fun p : Three R × Three R => π (mul₁₂ x y p.1 p.2)))

theorem products₃_zero (π : R →+* k) (hx : π x = 0) (hy : π y = 0) :
    products₃ π x y = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  change π (mul₁₂ x y p.1 p.2) = 0
  exact fibre₁₂ π x y hx hy _ _

/-- Necessary data in degrees two and three. A length-one projection kills
products modulo the maximal ideal. In degree three its difference from the
identity is decomposable on the fibre. Closure is the unary strict condition.
We do not require the maps to be idempotent, making this a weaker test. -/
structure UnaryLifts (π : R →+* k) (x y z : R) where
  p₂ : Three R →ₗ[R] Three R
  p₃ : R →ₗ[R] R
  kills : ∀ u v, reduce π (p₂ (mul₁₁ x y u v)) = 0
  complements : ∀ t, π (t-p₃ t) ∈ products₃ π x y
  closed : ∀ t, p₂ (D₃ x y z (p₃ t)) = D₃ x y z (p₃ t)

theorem no_unary_lifts (h : Regular x y z) (π : R →+* k)
    (hx : π x = 0) (hy : π y = 0) : ¬ Nonempty (UnaryLifts π x y z) := by
  rintro ⟨p⟩
  have ht := p.complements 1
  rw [products₃_zero π hx hy,Submodule.mem_bot,map_sub,map_one,sub_eq_zero] at ht
  have hb := p.kills (e₁ R) (e₂ R)
  rw [first_product] at hb
  have hb' : π (p.p₂ (e₁ R)).1=0 := congrArg (fun a : Three k => a.1) hb
  let l : Three R →ₗ[R] R :=
    (LinearMap.fst R R (R × R)).comp (LinearMap.id - p.p₂)
  have kill : l (D₃ x y z (p.p₃ 1))=0 := by
    change (D₃ x y z (p.p₃ 1) - p.p₂ (D₃ x y z (p.p₃ 1))).1=0
    rw [p.closed,sub_self]
    rfl
  have obs := row_obstruction h π hx hy l kill
  change π (p.p₃ 1)*π (1-(p.p₂ (e₁ R)).1)=0 at obs
  rw [← ht,map_sub,map_one,hb',sub_zero,mul_one] at obs
  exact one_ne_zero obs

end Obstruction

end P032Taylor
