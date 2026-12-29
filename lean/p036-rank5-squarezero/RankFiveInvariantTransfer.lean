import RankFiveAffineRelation
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.Quotient.Basic

namespace RankFiveInvariantTransfer
open RankFiveAffineRelation
variable {K U V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Exact naturality of (★) under a linear map intertwining both operators.
One statement is used for both native restriction and native quotient. -/
theorem relation_natural (f : U →ₗ[K] V)
    (A B : Module.End K U) (A' B' : Module.End K V)
    (hA : ∀x,f (A x)=A' (f x)) (hB : ∀x,f (B x)=B' (f x))
    (a ε b1 b0 β : K) (w : U) :
    f (quad (B+β • A) b1 b0 ((a+(2*ε-1)*β) • A w+
      cross (B+β • A) ε w)) =
    quad (B'+β • A') b1 b0 ((a+(2*ε-1)*β) • A' (f w)+
      cross (B'+β • A') ε (f w)) := by
  have hT (x : U) : f ((B+β • A) x)=(B'+β • A') (f x) := by
    simp [hA,hB,map_add,map_smul]
  simp only [quad_apply,cross_apply,map_add,map_sub,map_smul,hT,hA]

theorem affine_injective (f : U →ₗ[K] V) (hf : Function.Injective f)
    (A B : Module.End K U) (A' B' : Module.End K V)
    (hA : ∀x,f (A x)=A' (f x)) (hB : ∀x,f (B x)=B' (f x))
    (a ε b1 b0 : K) (h : Affine A' B' a ε b1 b0) :
    Affine A B a ε b1 b0 := by
  intro β w
  apply hf
  rw [relation_natural f A B A' B' hA hB a ε b1 b0 β w,h β (f w),map_zero]

theorem affine_surjective (f : U →ₗ[K] V) (hf : Function.Surjective f)
    (A B : Module.End K U) (A' B' : Module.End K V)
    (hA : ∀x,f (A x)=A' (f x)) (hB : ∀x,f (B x)=B' (f x))
    (a ε b1 b0 : K) (h : Affine A B a ε b1 b0) :
    Affine A' B' a ε b1 b0 := by
  intro β w
  obtain ⟨u,rfl⟩:=hf w
  rw [←relation_natural f A B A' B' hA hB a ε b1 b0 β u,h β u,map_zero]

def FourZero (A : Module.End K U) : Prop := ∀w,A (A (A (A w)))=0

theorem four_zero_injective (f : U →ₗ[K] V) (hf : Function.Injective f)
    (A : Module.End K U) (A' : Module.End K V)
    (hA : ∀x,f (A x)=A' (f x)) (h : FourZero A') : FourZero A := by
  intro w
  apply hf
  simp only [hA,map_zero]
  exact h (f w)

theorem four_zero_surjective (f : U →ₗ[K] V) (hf : Function.Surjective f)
    (A : Module.End K U) (A' : Module.End K V)
    (hA : ∀x,f (A x)=A' (f x)) (h : FourZero A) : FourZero A' := by
  intro w
  obtain ⟨u,rfl⟩:=hf w
  rw [←hA,←hA,←hA,←hA,h u,map_zero]

def Stable (A B : Module.End K U) (S : Submodule K U) : Prop :=
  (∀x∈S,A x∈S) ∧ (∀x∈S,B x∈S)

def qEnd (A : Module.End K U) (S : Submodule K U)
    (h : ∀x∈S,A x∈S) : Module.End K (U ⧸ S) :=
  S.mapQ S A h

theorem qEnd_mk (A : Module.End K U) (S : Submodule K U)
    (h : ∀x∈S,A x∈S) (x : U) :
    S.mkQ (A x)=qEnd A S h (S.mkQ x) := rfl

/-- The actual common invariant kernel from case II is a native Submodule. -/
theorem kernel_stable (A B : Module.End K U) (a ε b1 b0 β : K)
    (hα : a+(2*ε-1)*β≠0) (h : Affine A B a ε b1 b0) :
    Stable A B (LinearMap.ker (quad (B+β • A) b1 b0)) := by
  constructor
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact (invariant_kernel A B a ε b1 b0 β hα h x hx).1
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact (invariant_kernel A B a ε b1 b0 β hα h x hx).2

theorem restrict_affine (A B : Module.End K U) (S : Submodule K U)
    (hS : Stable A B S) (a ε b1 b0 : K) (h : Affine A B a ε b1 b0) :
    Affine (A.restrict hS.1) (B.restrict hS.2) a ε b1 b0 := by
  apply affine_injective S.subtype Subtype.val_injective
    (A.restrict hS.1) (B.restrict hS.2) A B
  · intro x; rfl
  · intro x; rfl
  · exact h

theorem quotient_affine (A B : Module.End K U) (S : Submodule K U)
    (hS : Stable A B S) (a ε b1 b0 : K) (h : Affine A B a ε b1 b0) :
    Affine (qEnd A S hS.1) (qEnd B S hS.2) a ε b1 b0 :=
  affine_surjective S.mkQ S.mkQ_surjective A B (qEnd A S hS.1) (qEnd B S hS.2)
    (qEnd_mk A S hS.1) (qEnd_mk B S hS.2) a ε b1 b0 h

theorem restrict_four_zero (A B : Module.End K U) (S : Submodule K U)
    (hS : Stable A B S) (h : FourZero A) : FourZero (A.restrict hS.1) :=
  four_zero_injective S.subtype Subtype.val_injective (A.restrict hS.1) A
    (fun _=>rfl) h

theorem quotient_four_zero (A B : Module.End K U) (S : Submodule K U)
    (hS : Stable A B S) (h : FourZero A) : FourZero (qEnd A S hS.1) :=
  four_zero_surjective S.mkQ S.mkQ_surjective A (qEnd A S hS.1) (qEnd_mk A S hS.1) h

#print axioms relation_natural
#print axioms affine_injective
#print axioms affine_surjective
#print axioms four_zero_injective
#print axioms four_zero_surjective
#print axioms kernel_stable
#print axioms restrict_affine
#print axioms quotient_affine
#print axioms restrict_four_zero
#print axioms quotient_four_zero
end RankFiveInvariantTransfer
