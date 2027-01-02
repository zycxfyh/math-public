/-
A projection lemma for the positive homological degree <= 3 pieces of a
quadratic tensor presentation. The input describes quotient vector
spaces, not the word-map conclusions needed by P032Transfer.
The separate graded tensor decomposition and fibre compatibility must
supply the quotient identifications from an arbitrary presentation.
-/
module
public import P032Transfer
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
open scoped TensorProduct

variable {R : Type} [CommRing R] [IsLocalRing R]
variable {A B C U V W : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

abbrev Words₃ (R U V W : Type) [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] :=
  W × (FromOne R U V × (V ⊗[R] U))

/-- Quadratic relations in homological degree two have only length two,
since all letters have positive degree. -/
def degreeTwoRel (rel : Submodule R (U ⊗[R] U)) :
    Submodule R (Words₂ R U V) :=
  (⊥ : Submodule R V).prod rel

structure QuotientPieces where
  rel : Submodule R (U ⊗[R] U)
  rel₃ : Submodule R (Words₃ R U V W)
  one : U ≃ₗ[R] A
  two : (Words₂ R U V ⧸ degreeTwoRel (R:=R) (U:=U) (V:=V) rel) ≃ₗ[R] B
  three : (Words₃ R U V W ⧸ rel₃) ≃ₗ[R] C

namespace QuotientPieces
variable (q : QuotientPieces (R:=R) (A:=A) (B:=B) (C:=C) (U:=U) (V:=V) (W:=W))

def b : Words₂ R U V →ₗ[R] B :=
  q.two.toLinearMap.comp (degreeTwoRel (R:=R) (U:=U) (V:=V) q.rel).mkQ

def allThree : Words₃ R U V W →ₗ[R] C :=
  q.three.toLinearMap.comp q.rel₃.mkQ

def c : W →ₗ[R] C :=
  q.allThree.comp (LinearMap.inl R W (FromOne R U V × (V ⊗[R] U)))

def j : FromOne R U V →ₗ[R] C :=
  q.allThree.comp ((LinearMap.inr R W (FromOne R U V × (V ⊗[R] U))).comp
    (LinearMap.inl R (FromOne R U V) (V ⊗[R] U)))

def l : V ⊗[R] U →ₗ[R] C :=
  q.allThree.comp ((LinearMap.inr R W (FromOne R U V × (V ⊗[R] U))).comp
    (LinearMap.inr R (FromOne R U V) (V ⊗[R] U)))

omit [IsLocalRing R] in
theorem gen₂ : Function.Surjective q.b :=
  q.two.surjective.comp (degreeTwoRel (R:=R) (U:=U) (V:=V) q.rel).mkQ_surjective

omit [IsLocalRing R] in
theorem gen₃ (r : C) : ∃ w t p, q.c w + q.j t + q.l p = r := by
  obtain ⟨⟨w,t,p⟩,h⟩ := (q.three.surjective.comp q.rel₃.mkQ_surjective) r
  refine ⟨w,t,p,?_⟩
  change q.allThree (w,(0,0)) + q.allThree (0,(t,0)) +
    q.allThree (0,(0,p)) = r
  rw [← map_add,← map_add]
  simpa [allThree] using h

omit [IsLocalRing R] in
theorem relations (v : V) (t : U ⊗[R] U) :
    q.b (v,t) = 0 ↔ v = 0 ∧ t ∈ q.rel := by
  change q.two ((degreeTwoRel (R:=R) (U:=U) (V:=V) q.rel).mkQ (v,t)) = 0 ↔ _
  rw [← map_zero q.two,q.two.injective.eq_iff,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change v ∈ (⊥ : Submodule R V) ∧ t ∈ q.rel ↔ _
  simp
end QuotientPieces

/-- Binary operations of a nonnegative homological A-infinity algebra,
restricted to degrees 0,1,2,3. Degree zero is R. The equations are
the arity-two Stasheff identity on the corresponding homogeneous
pairs. No associativity of m₂ over R is required. -/
structure BinaryFragment (s : Beginning R A B C) where
  p : R
  L : A →ₗ[R] A
  J : A →ₗ[R] A
  L₂ : B →ₗ[R] B
  J₂ : B →ₗ[R] B
  pair : A →ₗ[R] A →ₗ[R] B
  mix : A →ₗ[R] B →ₗ[R] C
  rev : B →ₗ[R] A →ₗ[R] C
  left₁ : ∀ a, s.f (L a) = p * s.f a
  right₁ : ∀ a, s.f (J a) = p * s.f a
  left₂ : ∀ b, s.g (L₂ b) = L (s.g b)
  right₂ : ∀ b, s.g (J₂ b) = J (s.g b)
  rule₁₁ : ∀ a a', s.g (pair a a') = s.f a • L a' - s.f a' • J a
  rule₁₂ : ∀ a b, s.h (mix a b) = s.f a • L₂ b - pair a (s.g b)
  rule₂₁ : ∀ b a, s.h (rev b a) = pair (s.g b) a + s.f a • J₂ b

namespace BinaryFragment
variable {s : Beginning R A B C}

def forward (m : BinaryFragment s) : ChainProduct s where
  p := m.p
  L := m.L
  J := m.J
  L₂ := m.L₂
  pair := m.pair
  mix := fun a b => m.mix a b
  left₁ := m.left₁
  right₁ := m.right₁
  left₂ := m.left₂
  rule₁₁ := m.rule₁₁
  rule₁₂ := m.rule₁₂

def opposite (m : BinaryFragment s) : ChainProduct s where
  p := m.p
  L := m.J
  J := m.L
  L₂ := m.J₂
  pair := -m.pair.flip
  mix := fun a b => m.rev b a
  left₁ := m.right₁
  right₁ := m.left₁
  left₂ := m.right₂
  rule₁₁ a b := by
    change s.g (-m.pair b a) = s.f a • m.J b - s.f b • m.L a
    rw [map_neg,m.rule₁₁,neg_sub]
  rule₁₂ a b := by
    change s.h (m.rev b a) = s.f a • m.J₂ b - (-m.pair (s.g b) a)
    rw [m.rule₂₁,sub_neg_eq_add,add_comm]
end BinaryFragment

/-- Equality in the actual residue-module quotient M/mM rather than
equality of products on the resolution over R. -/
def fibre {M : Type} [AddCommGroup M] [Module R M] :=
  (maximalIdeal R • (⊤ : Submodule R M)).mkQ

theorem fibre_difference {M : Type} [AddCommGroup M] [Module R M] {a b : M}
    (h : fibre (R:=R) a = fibre (R:=R) b) : a-b ∈ maximalIdeal R • (⊤ : Submodule R M) := by
  change (maximalIdeal R • (⊤ : Submodule R M)).mkQ a =
    (maximalIdeal R • (⊤ : Submodule R M)).mkQ b at h
  exact (Submodule.Quotient.eq _).1 h

variable {s : Beginning R A B C}

/-- Projection from the quotient coordinate data and the binary Stasheff
fragment. The three fibre identities express compatibility with ordinary
tensor concatenation after reduction, and the unary identity is
preservation of the degree-two letter module by d on degree-three letters.
These must be extracted from the global graded presentation. -/
def project_pieces
    (q : QuotientPieces (R:=R) (A:=A) (B:=B) (C:=C) (U:=U) (V:=V) (W:=W))
    (m : BinaryFragment s) (unit : residue R m.p = 1)
    (h₂ : ∀ u u', fibre (R:=R) (q.b (0,u ⊗ₜ[R] u')) =
      fibre (R:=R) (m.pair (q.one u) (q.one u')))
    (h₁₂ : ∀ u t, fibre (R:=R) (q.j (u ⊗ₜ[R] t)) =
      fibre (R:=R) (m.mix (q.one u) (q.b t)))
    (h₂₁ : ∀ (v : V) (u : U), fibre (R:=R) (q.l (v ⊗ₜ[R] u)) =
      fibre (R:=R) (m.rev (q.b (v,0)) (q.one u)))
    (hd : ∀ w, s.h (q.c w) ∈ LinearMap.range
      (q.b.comp (LinearMap.inl R V (U ⊗[R] U)))) :
    LowPresentation s U V W where
  forward := m.forward
  opposite := m.opposite
  unitF := unit
  unitO := unit
  a := q.one.toLinearMap
  b := q.b
  c := q.c
  j := q.j
  l := q.l
  rel := q.rel
  gen₁ := q.one.surjective
  gen₂ := q.gen₂
  gen₃ := q.gen₃
  relations := q.relations
  concat₂ u u' := fibre_difference (h₂ u u')
  concat₁₂ u t := fibre_difference (h₁₂ u t)
  concat₂₁ v u := fibre_difference (h₂₁ v u)
  unary w := by
    obtain ⟨v,hv⟩ := hd w
    exact ⟨v,hv.symm⟩

end P032Taylor
