/-
A surjective, genuinely graded algebra quotient yields surjective maps
on each homogeneous summand, not a separately assumed low-degree word
generation condition. The single kernel is the actual two-sided ideal.
-/
module
public import P032WordLength

@[expose] public section
noncomputable section
namespace P032Taylor
open DirectSum
open scoped TensorProduct

variable {R T Q : Type} [CommRing R] [Ring T] [Algebra R T]
  [Ring Q] [Algebra R Q]
variable (g : ℕ → Submodule R T) [GradedAlgebra g]
variable (h : ℕ → Submodule R Q) [GradedAlgebra h]

structure GradedQuotient (I : TwoSidedIdeal T) where
  q : T →ₐ[R] Q
  onto : Function.Surjective q
  homogeneous : ∀ n x, x ∈ g n → q x ∈ h n
  kernel : ∀ x, q x=0 ↔ x ∈ I

namespace GradedQuotient
variable {g h} {I : TwoSidedIdeal T} (q : GradedQuotient g h I)

def onGrade (n : ℕ) : g n →ₗ[R] h n :=
  (q.q.toLinearMap.comp (g n).subtype).codRestrict (h n)
    (fun x => q.homogeneous n x.val x.property)

theorem commute_project (n : ℕ) (x : T) :
    GradedAlgebra.proj h n (q.q x) = q.q (GradedAlgebra.proj g n x) := by
  classical
  let L := (GradedAlgebra.proj h n).comp q.q.toLinearMap
  let M := q.q.toLinearMap.comp (GradedAlgebra.proj g n)
  change L x=M x
  rw [← DirectSum.sum_support_decompose g x]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let y := DirectSum.decompose g x i
  change GradedAlgebra.proj h n (q.q y.val) = q.q (GradedAlgebra.proj g n y.val)
  by_cases hi : i=n
  · subst i
    rw [grade_project_same h (q.homogeneous n _ y.property),
      grade_project_same g y.property]
  · rw [grade_project_ne h (q.homogeneous i _ y.property) hi,
      grade_project_ne g y.property hi,map_zero]

theorem onGrade_surjective (n : ℕ) : Function.Surjective (q.onGrade n) := by
  intro x
  obtain ⟨y,hy⟩ := q.onto x.val
  refine ⟨⟨GradedAlgebra.proj g n y,?_⟩,?_⟩
  · rw [GradedAlgebra.proj_apply]
    exact (DirectSum.decompose g y n).property
  · apply Subtype.ext
    change q.q (GradedAlgebra.proj g n y)=x.val
    rw [← q.commute_project,hy,grade_project_same h x.property]

theorem onGrade_kernel (n : ℕ) (x : g n) :
    q.onGrade n x=0 ↔ x.val ∈ I := by
  constructor
  · intro hh
    exact (q.kernel _).mp (congrArg Subtype.val hh)
  · intro hh
    apply Subtype.ext
    exact (q.kernel _).mpr hh

end GradedQuotient

variable {X U V W A B C : Type}
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

abbrev homGradeFamily (R : Type) [CommRing R] (d : X → ℕ) :=
  fun n => HomGrade R d n

variable (d : X → ℕ) (hd : ∀ x, 0<d x)
variable (b₁ : Module.Basis (Letter d 1) R U)
variable (b₂ : Module.Basis (Letter d 2) R V)
variable (b₃ : Module.Basis (Letter d 3) R W)
variable {I₀ : TwoSidedIdeal (NativeWords R X)}
variable (q : GradedQuotient (homGradeFamily R d) h I₀)
variable (e₁ : h 1 ≃ₗ[R] A) (e₂ : h 2 ≃ₗ[R] B) (e₃ : h 3 ≃ₗ[R] C)

def actualHomogeneousMaps :
    HomogeneousQuotientMaps (A:=A) (B:=B) (C:=C)
      (wordEmbedOne d hd b₁) (wordEmbedTwo d hd b₁ b₂)
      (wordEmbedThree d hd b₁ b₂ b₃) I₀ where
  f₁ := e₁.toLinearMap.comp ((q.onGrade 1).comp (gradeOneIso d hd b₁).toLinearMap)
  f₂ := e₂.toLinearMap.comp ((q.onGrade 2).comp (gradeTwoIso d hd b₁ b₂).toLinearMap)
  f₃ := e₃.toLinearMap.comp ((q.onGrade 3).comp (gradeThreeIso d hd b₁ b₂ b₃).toLinearMap)
  onto₁ := e₁.surjective.comp ((q.onGrade_surjective 1).comp (gradeOneIso d hd b₁).surjective)
  onto₂ := e₂.surjective.comp ((q.onGrade_surjective 2).comp (gradeTwoIso d hd b₁ b₂).surjective)
  onto₃ := e₃.surjective.comp ((q.onGrade_surjective 3).comp (gradeThreeIso d hd b₁ b₂ b₃).surjective)
  ker₁ u := by
    change e₁ (q.onGrade 1 (gradeOneIso d hd b₁ u)) = 0 ↔ _
    rw [← map_zero e₁,e₁.injective.eq_iff,q.onGrade_kernel]
    rfl
  ker₂ u := by
    change e₂ (q.onGrade 2 (gradeTwoIso d hd b₁ b₂ u)) = 0 ↔ _
    rw [← map_zero e₂,e₂.injective.eq_iff,q.onGrade_kernel]
    rfl
  ker₃ u := by
    change e₃ (q.onGrade 3 (gradeThreeIso d hd b₁ b₂ b₃ u)) = 0 ↔ _
    rw [← map_zero e₃,e₃.injective.eq_iff,q.onGrade_kernel]
    rfl

end P032Taylor
