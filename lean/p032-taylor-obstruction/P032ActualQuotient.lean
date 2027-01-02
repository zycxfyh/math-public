/-
Kernel and quotient transport from a graded tensor word map.
Only the homogeneous length separation is used here; the length-graded
ideal itself is the native TwoSidedIdeal.span, not a supplied word kernel.
-/
module
public import P032StrictProjection
public import P032LengthIdeal
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R T : Type} [CommRing R] [Ring T] [Algebra R T]
variable {U V W A B C : Type}
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable (g : ℕ → Submodule R T) [GradedAlgebra g]
variable (rel : Submodule R T) (hr : rel ≤ g 2)
variable (hscalar : ∀ x ∈ g 0, ∃ r : R, x=algebraMap R T r)
def degreeTwoPullback (L : Words₂ R U V →ₗ[R] T) : Submodule R (U ⊗[R] U) :=
  rel.comap (L.comp (LinearMap.inr R V (U ⊗[R] U)))

include hr hscalar

theorem degreeTwo_kernel_from_span (L : Words₂ R U V →ₗ[R] T)
    (hL : Function.Injective L)
    (h₁ : ∀ v : V, L (v,0) ∈ g 1)
    (h₂ : ∀ t : U ⊗[R] U, L (0,t) ∈ g 2)
    (v : V) (t : U ⊗[R] U) :
    L (v,t) ∈ TwoSidedIdeal.span (rel : Set T) ↔
      v=0 ∧ t ∈ degreeTwoPullback rel L := by
  constructor
  · intro hm
    have hp := (quadratic_ideal_projections g rel hr hscalar hm).1
    have he : L (v,t)=L (v,0)+L (0,t) := by
      rw [← map_add]; simp
    rw [he,map_add,grade_project_same g (h₁ v),
      grade_project_ne g (h₂ t) (by decide : 2≠1),add_zero] at hp
    have hv : (v,(0 : U ⊗[R] U))=0 := hL (hp.trans (map_zero L).symm)
    have hv' : v=0 := congrArg Prod.fst hv
    refine ⟨hv',?_⟩
    subst v
    exact (quadratic_ideal_length_two g rel hr hscalar (h₂ t)).mp hm
  · rintro ⟨rfl,ht⟩
    exact TwoSidedIdeal.subset_span ht

theorem degreeOne_kernel_from_span (L : U →ₗ[R] T)
    (hL : Function.Injective L) (h₁ : ∀ u, L u ∈ g 1)
    (u : U) (h : L u ∈ TwoSidedIdeal.span (rel : Set T)) : u=0 :=
  hL ((quadratic_ideal_length_one g rel hr hscalar (h₁ u) h).trans (map_zero L).symm)

omit hr hscalar

/-- A degree-preserving quotient map on the actual homogeneous pieces.
Its kernel equivalences express quotient by the same specified ideal,
not arbitrary relation or length assumptions on the word maps. -/
structure HomogeneousQuotientMaps
    (T₁ : U →ₗ[R] T) (T₂ : Words₂ R U V →ₗ[R] T)
    (T₃ : Words₃ R U V W →ₗ[R] T) (I : TwoSidedIdeal T) where
  f₁ : U →ₗ[R] A
  f₂ : Words₂ R U V →ₗ[R] B
  f₃ : Words₃ R U V W →ₗ[R] C
  onto₁ : Function.Surjective f₁
  onto₂ : Function.Surjective f₂
  onto₃ : Function.Surjective f₃
  ker₁ : ∀ u, f₁ u=0 ↔ T₁ u ∈ I
  ker₂ : ∀ t, f₂ t=0 ↔ T₂ t ∈ I
  ker₃ : ∀ t, f₃ t=0 ↔ T₃ t ∈ I

/-- The induced quotient equivalence has the original linear map as
its composite with the native quotient map. -/
def quotientEquivExact {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : Submodule R M)
    (f : M →ₗ[R] N) (hk : LinearMap.ker f=p) (hf : Function.Surjective f) :
    (M ⧸ p) ≃ₗ[R] N :=
  LinearEquiv.ofBijective (p.liftQ f hk.symm.le)
    ⟨(LinearMap.ker_eq_bot).1 (Submodule.ker_liftQ_eq_bot _ _ _ hk.le),
      (by
        intro y
        obtain ⟨x,rfl⟩ := hf y
        exact ⟨p.mkQ x,by rw [← LinearMap.comp_apply,Submodule.liftQ_mkQ]⟩)⟩

theorem quotientEquivExact_mk {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : Submodule R M)
    (f : M →ₗ[R] N) (hk : LinearMap.ker f=p) (hf : Function.Surjective f) (x : M) :
    quotientEquivExact p f hk hf (p.mkQ x)=f x := by
  change p.liftQ f hk.symm.le (p.mkQ x)=f x
  rw [← LinearMap.comp_apply,Submodule.liftQ_mkQ]

include hr hscalar

/-- Construct the three actual quotient identifications. In degree one
the quotient kernel is zero; in degree two the ideal intersection is
proved above; in degree three it is the actual kernel of the quotient
map. -/
def project_actual_quotient
    (T₁ : U →ₗ[R] T) (T₂ : Words₂ R U V →ₗ[R] T)
    (T₃ : Words₃ R U V W →ₗ[R] T)
    (h₁i : Function.Injective T₁) (h₂i : Function.Injective T₂)
    (h₁ : ∀ u, T₁ u ∈ g 1) (h₂₁ : ∀ v : V, T₂ (v,0) ∈ g 1)
    (h₂₂ : ∀ t : U ⊗[R] U, T₂ (0,t) ∈ g 2)
    (q : HomogeneousQuotientMaps (A:=A) (B:=B) (C:=C) T₁ T₂ T₃
      (TwoSidedIdeal.span (rel : Set T))) :
    QuotientPieces (R:=R) (A:=A) (B:=B) (C:=C) (U:=U) (V:=V) (W:=W) where
  rel := degreeTwoPullback rel T₂
  rel₃ := LinearMap.ker q.f₃
  one := LinearEquiv.ofBijective q.f₁ ⟨(by
    apply (LinearMap.ker_eq_bot).1
    apply (Submodule.eq_bot_iff _).2
    intro u hu
    exact degreeOne_kernel_from_span g rel hr hscalar T₁ h₁i h₁ u ((q.ker₁ u).mp hu)),
    q.onto₁⟩
  two := by
    have hk : LinearMap.ker q.f₂ = degreeTwoRel (degreeTwoPullback rel T₂) := by
      ext ⟨v,t⟩
      change q.f₂ (v,t)=0 ↔ (v∈(⊥ : Submodule R V) ∧ t∈degreeTwoPullback rel T₂)
      rw [q.ker₂,degreeTwo_kernel_from_span g rel hr hscalar T₂ h₂i h₂₁ h₂₂]
      simp
    exact quotientEquivExact _ q.f₂ hk q.onto₂
  three := quotientEquivExact _ q.f₃ rfl q.onto₃

end P032Taylor
