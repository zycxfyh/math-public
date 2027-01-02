/-
The length projections of the native word algebra separate the
one-letter summand and quadratic-word summand of homological degree two.
Together with P032LengthIdeal this supplies the actual homogeneous
kernel proof before transport to a proposed resolution.
-/
module
public import P032WordConcat
public import P032ActualQuotient

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R X : Type} [CommRing R]
variable {U V : Type} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V]

abbrev lengthGrade (R X : Type) [CommRing R] :
    ℕ → Submodule R (NativeWords R X) :=
  AddMonoidAlgebra.gradeBy R (wordLengthHom (X:=X))

theorem lengthGrade_zero_scalar (x : NativeWords R X) (hx : x ∈ lengthGrade R X 0) :
    ∃ r : R, x=algebraMap R (NativeWords R X) r := by
  classical
  refine ⟨x.coeff 0,?_⟩
  change x=AddMonoidAlgebra.single 0 (x.coeff 0)
  apply AddMonoidAlgebra.coeff_injective
  ext w
  by_cases hw : w=0
  · subst w
    simp
  · have hz : x.coeff w=0 := by
      by_contra hn
      have hh := hx w (Finsupp.mem_support_iff.mpr hn)
      change w.toMul.length=0 at hh
      exact hw (congrArg Additive.ofMul (FreeMonoid.length_eq_zero.mp hh))
    simp [AddMonoidAlgebra.coeff_single,hw,Ne.symm hw,hz]

variable (d : X → ℕ) (hd : ∀ x, 0<d x)
variable (b₁ : Module.Basis (Letter d 1) R U)
variable (b₂ : Module.Basis (Letter d 2) R V)

theorem wordEmbedOne_length (u : U) :
    wordEmbedOne d hd b₁ u ∈ lengthGrade R X 1 := by
  let f := wordEmbedOne d hd b₁
  have h : (GradedAlgebra.proj (lengthGrade R X) 1).comp f = f := by
    apply b₁.ext
    intro i
    change GradedAlgebra.proj (lengthGrade R X) 1 (f (b₁ i)) = f (b₁ i)
    rw [show f (b₁ i)=_ from wordEmbedOne_basis d hd b₁ i]
    apply grade_project_same
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
  have he := congrArg (fun l : U →ₗ[R] NativeWords R X => l u) h
  change GradedAlgebra.proj (lengthGrade R X) 1 (f u) = f u at he
  rw [← he,GradedAlgebra.proj_apply]
  exact (DirectSum.decompose (lengthGrade R X) (f u) 1).property

theorem wordEmbedTwo_letter_length (v : V) :
    wordEmbedTwo d hd b₁ b₂ (v,0) ∈ lengthGrade R X 1 := by
  let f := (wordEmbedTwo d hd b₁ b₂).comp (LinearMap.inl R V (U ⊗[R] U))
  have h : (GradedAlgebra.proj (lengthGrade R X) 1).comp f = f := by
    apply b₂.ext
    intro i
    change GradedAlgebra.proj (lengthGrade R X) 1 (f (b₂ i)) = f (b₂ i)
    have he := wordEmbedTwo_basis d hd b₁ b₂ (.inl i)
    rw [Module.Basis.prod_apply] at he
    change f (b₂ i) = _ at he
    rw [he]
    apply grade_project_same
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
  have he := congrArg (fun l : V →ₗ[R] NativeWords R X => l v) h
  change GradedAlgebra.proj (lengthGrade R X) 1 (f v) = f v at he
  change f v ∈ _
  rw [← he,GradedAlgebra.proj_apply]
  exact (DirectSum.decompose (lengthGrade R X) (f v) 1).property

theorem wordEmbedTwo_tensor_length (t : U ⊗[R] U) :
    wordEmbedTwo d hd b₁ b₂ (0,t) ∈ lengthGrade R X 2 := by
  let f := (wordEmbedTwo d hd b₁ b₂).comp (LinearMap.inr R V (U ⊗[R] U))
  have h : (GradedAlgebra.proj (lengthGrade R X) 2).comp f = f := by
    apply (b₁.tensorProduct b₁).ext
    rintro ⟨i,j⟩
    change GradedAlgebra.proj (lengthGrade R X) 2
      (f ((b₁.tensorProduct b₁) (i,j))) = _
    have he := wordEmbedTwo_basis d hd b₁ b₂ (.inr (i,j))
    rw [Module.Basis.prod_apply] at he
    change f ((b₁.tensorProduct b₁) (i,j)) = _ at he
    simp only [he]
    apply grade_project_same
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
  have he := congrArg (fun l : (U ⊗[R] U) →ₗ[R] NativeWords R X => l t) h
  change GradedAlgebra.proj (lengthGrade R X) 2 (f t) = f t at he
  change f t ∈ _
  rw [← he,GradedAlgebra.proj_apply]
  exact (DirectSum.decompose (lengthGrade R X) (f t) 2).property

end P032Taylor
