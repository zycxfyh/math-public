/-
  Binary chain identities and low-degree words on arbitrary modules.
  No choice of coordinates or projection occurs in LowPresentation.
-/
module
public import P032Coordinates
public import P032Words

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
open scoped TensorProduct

variable {R : Type} [CommRing R] [IsLocalRing R] {x y z : R}
variable {A B C : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable {U V W : Type} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A fragment of the binary Leibniz rule on a resolution beginning with s.
L, J, L₂ are the left and right actions of 1 needed for these identities.
For the reverse ordered product take the graded opposite of the pairing. -/
structure ChainProduct (s : Beginning R A B C) where
  p : R
  L : A →ₗ[R] A
  J : A →ₗ[R] A
  L₂ : B → B
  pair : A →ₗ[R] A →ₗ[R] B
  mix : A → B → C
  left₁ : ∀ a, s.f (L a) = p * s.f a
  right₁ : ∀ a, s.f (J a) = p * s.f a
  left₂ : ∀ b, s.g (L₂ b) = L (s.g b)
  rule₁₁ : ∀ a a', s.g (pair a a') = s.f a • L a' - s.f a' • J a
  rule₁₂ : ∀ a b, s.h (mix a b) = s.f a • L₂ b - pair a (s.g b)

variable {s : Beginning R A B C}

def ChainProduct.pairIn (m : ChainProduct s) (E : Coordinates x y z s) :
    Three R →ₗ[R] Three R →ₗ[R] Three R where
  toFun a := E.u.symm.toLinearMap.comp ((m.pair (E.e a)).comp E.e.toLinearMap)
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change E.u.symm (m.pair (E.e (a+b)) (E.e c)) =
      E.u.symm (m.pair (E.e a) (E.e c)) + E.u.symm (m.pair (E.e b) (E.e c))
    rw [map_add,map_add,LinearMap.add_apply,map_add]
  map_smul' r a := by
    apply LinearMap.ext
    intro c
    change E.u.symm (m.pair (E.e (r • a)) (E.e c)) =
      r • E.u.symm (m.pair (E.e a) (E.e c))
    rw [map_smul,map_smul,LinearMap.smul_apply,map_smul]

def ChainProduct.transfer (m : ChainProduct s) (E : Coordinates x y z s) :
    Pairing x y z where
  p := m.p
  L := E.e.symm.toLinearMap.comp (m.L.comp E.e.toLinearMap)
  J := E.e.symm.toLinearMap.comp (m.J.comp E.e.toLinearMap)
  L₂ b := E.u.symm (m.L₂ (E.u b))
  B := m.pairIn E
  C a b := E.v.symm (m.mix (E.e a) (E.u b))
  left₁ a := by
    change d₁ x y z (E.e.symm (m.L (E.e a))) = m.p * d₁ x y z a
    rw [← E.comm₁,LinearEquiv.apply_symm_apply,m.left₁,E.comm₁]
  right₁ a := by
    change d₁ x y z (E.e.symm (m.J (E.e a))) = m.p * d₁ x y z a
    rw [← E.comm₁,LinearEquiv.apply_symm_apply,m.right₁,E.comm₁]
  left₂ b := by
    change d₂ x y z (E.u.symm (m.L₂ (E.u b))) = E.e.symm (m.L (E.e (d₂ x y z b)))
    apply E.e.injective
    rw [← E.comm₂,LinearEquiv.apply_symm_apply,m.left₂,E.comm₂,LinearEquiv.apply_symm_apply]
  rule₁₁ a b := by
    change d₂ x y z (E.u.symm (m.pair (E.e a) (E.e b))) =
      d₁ x y z a • E.e.symm (m.L (E.e b)) - d₁ x y z b • E.e.symm (m.J (E.e a))
    apply E.e.injective
    rw [← E.comm₂,LinearEquiv.apply_symm_apply,m.rule₁₁,E.comm₁,E.comm₁,
      map_sub,map_smul,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rule₁₂ a b := by
    change d₃ x y z (E.v.symm (m.mix (E.e a) (E.u b))) =
      d₁ x y z a • E.u.symm (m.L₂ (E.u b)) - E.u.symm (m.pair (E.e a) (E.e (d₂ x y z b)))
    apply E.u.injective
    rw [← E.comm₃,LinearEquiv.apply_symm_apply,m.rule₁₂,E.comm₁,E.comm₂,
      map_sub,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- The relevant truncation of a proposed presentation. The products agree
with the word maps only modulo the maximal ideal. We impose the full quadratic
description only in degree two, and ask for no higher operation. -/
structure WordData (s : Beginning R A B C)
    (U V W : Type) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] where
  forward : ChainProduct s
  opposite : ChainProduct s
  unitF : residue R forward.p = 1
  unitO : residue R opposite.p = 1
  a : U →ₗ[R] A
  b : Words₂ R U V →ₗ[R] B
  c : W →ₗ[R] C
  j : FromOne R U V →ₗ[R] C
  l : V ⊗[R] U →ₗ[R] C
  rel : Submodule R (U ⊗[R] U)
  gen₁ : Function.Surjective a
  gen₂ : Function.Surjective b
  gen₃ : ∀ r, ∃ w t q, c w + j t + l q = r
  relations : ∀ v t, b (v,t) = 0 ↔ v = 0 ∧ t ∈ rel
  concat₂ : ∀ u u', b (0,u ⊗ₜ[R] u') - forward.pair (a u) (a u') ∈
    maximalIdeal R • (⊤ : Submodule R B)
  concat₁₂ : ∀ u t, j (u ⊗ₜ[R] t) - forward.mix (a u) (b t) ∈
    maximalIdeal R • (⊤ : Submodule R C)
  concat₂₁ : ∀ v u, l (v ⊗ₜ[R] u) - opposite.mix (a u) (b (v,0)) ∈
    maximalIdeal R • (⊤ : Submodule R C)

/-- Add only the degree-three part of unary closure. -/
structure LowPresentation (s : Beginning R A B C)
    (U V W : Type) [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] extends WordData s U V W where
  unary : ∀ w, ∃ v, s.h (c w) = b (v,0)

def LowPresentation.transfer (p : LowPresentation s U V W) (E : Coordinates x y z s) :
    Words (residue R) x y z U V W where
  forward := p.forward.transfer E
  opposite := p.opposite.transfer E
  unitF := p.unitF
  unitO := p.unitO
  a := E.e.symm.toLinearMap.comp p.a
  b := E.u.symm.toLinearMap.comp p.b
  c := E.v.symm.toLinearMap.comp p.c
  j := E.v.symm.toLinearMap.comp p.j
  l := E.v.symm.toLinearMap.comp p.l
  rel := p.rel
  gen₁ := E.e.symm.surjective.comp p.gen₁
  gen₂ := E.u.symm.surjective.comp p.gen₂
  gen₃ r := by
    obtain ⟨w,t,q,e⟩ := p.gen₃ (E.v r)
    refine ⟨w,t,q,?_⟩
    change E.v.symm (p.c w) + E.v.symm (p.j t) + E.v.symm (p.l q) = r
    rw [← map_add,← map_add,e,LinearEquiv.symm_apply_apply]
  relations v t := by
    change E.u.symm (p.b (v,t)) = 0 ↔ v = 0 ∧ t ∈ p.rel
    rw [← map_zero E.u.symm,E.u.symm.injective.eq_iff,p.relations]
  concat₂ u u' := by
    change reduce (residue R) (E.u.symm (p.b (0,u ⊗ₜ[R] u'))) = reduce (residue R)
      (E.u.symm (p.forward.pair (E.e (E.e.symm (p.a u))) (E.e (E.e.symm (p.a u')))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact reduce_vector E.u.symm.toLinearMap (p.concat₂ u u')
  concat₁₂ u t := by
    change residue R (E.v.symm (p.j (u ⊗ₜ[R] t))) = residue R
      (E.v.symm (p.forward.mix (E.e (E.e.symm (p.a u))) (E.u (E.u.symm (p.b t)))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact reduce_row E.v.symm.toLinearMap (p.concat₁₂ u t)
  concat₂₁ v u := by
    change residue R (E.v.symm (p.l (v ⊗ₜ[R] u))) = residue R
      (E.v.symm (p.opposite.mix (E.e (E.e.symm (p.a u))) (E.u (E.u.symm (p.b (v,0))))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact reduce_row E.v.symm.toLinearMap (p.concat₂₁ v u)
  unary w := by
    obtain ⟨v,hv⟩ := p.unary w
    refine ⟨v,?_⟩
    change d₃ x y z (E.v.symm (p.c w)) = E.u.symm (p.b (v,0))
    apply E.u.injective
    rw [← E.comm₃,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hv]

/-- No finite projective minimal beginning with this augmentation ideal can
carry even the indicated part of a strict presentation. -/
theorem no_low_presentation [IsDomain R] [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B] [Module.Finite R C] [Module.Projective R C]
    (s : Beginning R A B C) (reg : Regular x y z)
    (hx : residue R x = 0) (hy : residue R y = 0) (hz : residue R z = 0)
    (im : ∀ r, (∃ a, d₁ x y z a = r) ↔ ∃ a, s.f a = r) :
    ¬ Nonempty (LowPresentation s U V W) := by
  rintro ⟨p⟩
  obtain ⟨E⟩ := comparison s reg hx hy hz im
  exact Words.impossible reg hx hy hz ⟨p.transfer E⟩

end P032Taylor
