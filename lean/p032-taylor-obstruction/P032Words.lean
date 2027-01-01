/-
  Extract the forbidden projections from homological degrees 1 to 3 of
  a quadratic presentation. The binary products on the resolution need
  agree with concatenation only after reduction.
-/
module
public import P032Products
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R k : Type} [CommRing R] [Field k] {x y z : R}
variable {U V W : Type} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- All words of *homological* degree two. U, V and W denote the
letters of homological degrees one, two and three respectively. -/
abbrev Words₂ (R U V : Type) [CommRing R] [AddCommGroup U] [Module R U] :=
  V × (U ⊗[R] U)

/-- Degree-three words beginning in degree one include both the two-letter
words of type (1,2) and the three-letter words of type (1,1,1). -/
abbrev FromOne (R U V : Type) [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] := U ⊗[R] (Words₂ R U V)

/-- Degree-wise data before taking any length-one projection. In degree two
we allow any space of quadratic relations. In degree three even the kernel
of the word map is unrestricted. No rank of a generator space is assumed. -/
structure Words (π : R →+* k) (x y z : R)
    (U V W : Type) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] where
  forward : Pairing x y z
  opposite : Pairing x y z
  unitF : π forward.p = 1
  unitO : π opposite.p = 1
  a : U →ₗ[R] Three R
  b : Words₂ R U V →ₗ[R] Three R
  c : W →ₗ[R] R
  j : FromOne R U V →ₗ[R] R
  l : V ⊗[R] U →ₗ[R] R
  rel : Submodule R (U ⊗[R] U)
  gen₁ : Function.Surjective a
  gen₂ : Function.Surjective b
  gen₃ : ∀ r, ∃ w s t, c w + j s + l t = r
  relations : ∀ v t, b (v,t) = 0 ↔ v = 0 ∧ t ∈ rel
  concat₂ : ∀ u u', reduce π (b (0,u ⊗ₜ[R] u')) = reduce π (forward.B (a u) (a u'))
  concat₁₂ : ∀ u s, π (j (u ⊗ₜ[R] s)) = π (forward.C (a u) (b s))
  concat₂₁ : ∀ v u, π (l (v ⊗ₜ[R] u)) = π (opposite.C (a u) (b (v,0)))
  unary : ∀ w, ∃ v, D₃ x y z (c w) = b (v,0)

namespace Words

variable {π : R →+* k}

/-- Quadratic relations suffice to descend the letter projection.
There is no freeness or splitting assumption on the letters. -/
theorem project (s : Words π x y z U V W) :
    ∃ P : Three R →ₗ[R] Three R, ∀ v t, P (s.b (v,t)) = s.b (v,0) := by
  obtain ⟨g,hg⟩ := lift_three (LinearMap.id : Three R →ₗ[R] Three R) s.b s.gen₂
  let p : Words₂ R U V →ₗ[R] Words₂ R U V :=
    (LinearMap.inl R V (U ⊗[R] U)).comp (LinearMap.fst R V (U ⊗[R] U))
  refine ⟨s.b.comp (p.comp g), ?_⟩
  intro v t
  let u := g (s.b (v,t))
  have h : s.b (u-(v,t)) = 0 := by rw [map_sub,show s.b u = s.b (v,t) from hg _,sub_self]
  have hv : u.1 - v = 0 := ((s.relations _ _).mp h).1
  change s.b (u.1,0) = s.b (v,0)
  rw [sub_eq_zero.mp hv]

theorem tensor_vanish (f : U ⊗[R] V →ₗ[R] R)
    (h : ∀ u v, π (f (u ⊗ₜ[R] v)) = 0) (t : U ⊗[R] V) : π (f t) = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => exact h u v
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

variable [IsDomain R]

/-- All mixed words go to zero on the fibre, including length three.
Thus a single letter combination represents one after reduction. -/
theorem top_letter (s : Words π x y z U V W)
    (h : Regular x y z) (hx : π x = 0) (hy : π y = 0) (hz : π z = 0) :
    ∃ w, π (s.c w) = 1 := by
  obtain ⟨w,t,r,eq⟩ := s.gen₃ 1
  have hj : π (s.j t) = 0 := tensor_vanish s.j (fun u v =>
    (s.concat₁₂ u v).trans ((all_pairings h s.forward π hx hy hz s.unitF).2 _ _)) t
  have hl : π (s.l r) = 0 := tensor_vanish s.l (fun v u =>
    (s.concat₂₁ v u).trans ((all_pairings h s.opposite π hx hy hz s.unitO).2 _ _)) r
  have e := congrArg π eq
  rw [map_add,map_add,hj,hl,add_zero,add_zero,map_one] at e
  exact ⟨w,e⟩

/-- Both projections and all three low-degree conditions now follow
from the word maps, their fibre multiplication, and the unary condition. -/
theorem projections (s : Words π x y z U V W)
    (h : Regular x y z) (hx : π x = 0) (hy : π y = 0) (hz : π z = 0) :
    Nonempty (SplitData π x y z) := by
  obtain ⟨P,hP⟩ := s.project
  obtain ⟨w,hw⟩ := s.top_letter h hx hy hz
  obtain ⟨v,hv⟩ := s.unary w
  let Q := (LinearMap.id : R →ₗ[R] R).smulRight (s.c w)
  refine ⟨⟨s.forward,s.opposite,s.unitF,s.unitO,P,Q,?_,?_,?_⟩⟩
  · intro a b
    obtain ⟨u,rfl⟩ := s.gen₁ a
    obtain ⟨u',rfl⟩ := s.gen₁ b
    rw [← red_congr π P (s.concat₂ u u'),hP]
    have hb : s.b (0,0) = 0 := map_zero s.b
    rw [hb]
    simp [reduce]
  · intro t
    change π (t - t*s.c w) ∈ _
    rw [map_sub,map_mul,hw,mul_one,sub_self]
    exact Submodule.zero_mem _
  · intro t
    change P (d₃ x y z (t • s.c w)) = d₃ x y z (t • s.c w)
    change d₃ x y z (s.c w) = s.b (v,0) at hv
    rw [map_smul,map_smul,hv,hP]

theorem impossible (h : Regular x y z) (hx : π x = 0) (hy : π y = 0) (hz : π z = 0) :
    ¬ Nonempty (Words π x y z U V W) := by
  rintro ⟨s⟩
  exact no_split_data h π hx hy hz (s.projections h hx hy hz)

end Words

end P032Taylor
