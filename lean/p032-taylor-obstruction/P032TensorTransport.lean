/-
Transport an actual TensorAlgebra quotient by the image of quadratic
relations into the native word-algebra representation. The kernel is
transported as the same generated two-sided ideal.
-/
module
public import P032Letter

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R X M T S Q : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [Ring T] [Algebra R T] [Ring S] [Algebra R S]
  [Ring Q] [Algebra R Q]

theorem span_transport (e : T ≃ₐ[R] S) (rel : Submodule R T) (x : S) :
    x ∈ TwoSidedIdeal.span (rel.map e.toLinearMap : Set S) ↔
      e.symm x ∈ TwoSidedIdeal.span (rel : Set T) := by
  have h₁ : TwoSidedIdeal.span (rel.map e.toLinearMap : Set S) ≤
      (TwoSidedIdeal.span (rel : Set T)).comap e.symm := by
    apply TwoSidedIdeal.span_le.mpr
    intro y hy
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hy
    apply (TwoSidedIdeal.mem_comap e.symm).mpr
    change e.symm (e u) ∈ _
    rw [AlgEquiv.symm_apply_apply]
    exact TwoSidedIdeal.subset_span hu
  have h₂ : TwoSidedIdeal.span (rel : Set T) ≤
      (TwoSidedIdeal.span (rel.map e.toLinearMap : Set S)).comap e := by
    apply TwoSidedIdeal.span_le.mpr
    intro y hy
    apply (TwoSidedIdeal.mem_comap e).mpr
    exact TwoSidedIdeal.subset_span (Submodule.mem_map.mpr ⟨y,hy,rfl⟩)
  constructor
  · intro hx
    exact (TwoSidedIdeal.mem_comap e.symm).mp (h₁ hx)
  · intro hx
    have hh := (TwoSidedIdeal.mem_comap e).mp (h₂ hx)
    simpa using hh

def tensorTwo : M ⊗[R] M →ₗ[R] TensorAlgebra R M :=
  (LinearMap.mul' R (TensorAlgebra R M)).comp
    (TensorProduct.map (TensorAlgebra.ι R) (TensorAlgebra.ι R))

theorem tensorWordIso_ι_basis (b : Module.Basis X R M) (i : X) :
    tensorWordIso b (TensorAlgebra.ι R (b i)) =
      AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i)) 1 := by
  simp [tensorWordIso,FreeAlgebra.equivMonoidAlgebraFreeMonoid,
    MonoidAlgebra.of]

theorem tensorWordIso_ι_length (b : Module.Basis X R M) (v : M) :
    tensorWordIso b (TensorAlgebra.ι R v) ∈ lengthGrade R X 1 := by
  let f := (tensorWordIso b).toLinearMap.comp (TensorAlgebra.ι R)
  have h : (GradedAlgebra.proj (lengthGrade R X) 1).comp f = f := by
    apply b.ext
    intro i
    change GradedAlgebra.proj (lengthGrade R X) 1 (f (b i))=f (b i)
    have he := tensorWordIso_ι_basis b i
    change f (b i)=_ at he
    rw [he]
    apply grade_project_same
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
  have he := congrArg (fun l : M →ₗ[R] NativeWords R X => l v) h
  change GradedAlgebra.proj (lengthGrade R X) 1 (f v)=f v at he
  change f v ∈ _
  rw [← he,GradedAlgebra.proj_apply]
  exact (DirectSum.decompose (lengthGrade R X) (f v) 1).property

def relationInWords (b : Module.Basis X R M) (W : Submodule R (M ⊗[R] M)) :
    Submodule R (NativeWords R X) :=
  (W.map (tensorTwo (R:=R))).map (tensorWordIso b).toLinearMap

theorem relationInWords_length (b : Module.Basis X R M) (W : Submodule R (M ⊗[R] M)) :
    relationInWords b W ≤ lengthGrade R X 2 := by
  have hf : ∀ v : M ⊗[R] M, tensorWordIso b (tensorTwo v) ∈ lengthGrade R X 2 := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a c =>
      simp only [tensorTwo,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
        map_mul]
      exact SetLike.mul_mem_graded (tensorWordIso_ι_length b a) (tensorWordIso_ι_length b c)
    | add a c ha hc => rw [map_add,map_add]; exact add_mem ha hc
  intro x hx
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hu
  exact hf v

variable (d : X → ℕ)
variable (h : ℕ → Submodule R Q) [GradedAlgebra h]

def transportTensorQuotient (b : Module.Basis X R M)
    (W : Submodule R (M ⊗[R] M)) (q : TensorAlgebra R M →ₐ[R] Q)
    (onto : Function.Surjective q)
    (kernel : ∀ t,q t=0 ↔ t ∈ TwoSidedIdeal.span (W.map (tensorTwo (R:=R)) : Set _))
    (graded : ∀ n t, tensorWordIso b t ∈ HomGrade R d n → q t ∈ h n) :
    GradedQuotient (homGradeFamily R d) h
      (TwoSidedIdeal.span (relationInWords b W : Set (NativeWords R X))) where
  q := q.comp (tensorWordIso b).symm.toAlgHom
  onto := onto.comp (tensorWordIso b).symm.surjective
  homogeneous n t ht := graded n _ (by simpa using ht)
  kernel t := by
    change q ((tensorWordIso b).symm t)=0 ↔ _
    rw [kernel]
    exact (span_transport (tensorWordIso b) (W.map (tensorTwo (R:=R))) t).symm


/-- The degree-n letter module maps into the full graded free generator
module through the genuine homogeneous basis, preserving letter names. -/
def letterInTotal {L : Type} [AddCommGroup L] [Module R L]
    (B : Module.Basis X R M) (n : ℕ) (b : Module.Basis (Letter d n) R L) : L →ₗ[R] M :=
  (Finsupp.linearCombination R (fun i : Letter d n => B i.val)).comp b.repr.toLinearMap

theorem tensorWordIso_ι_letter {L : Type} [AddCommGroup L] [Module R L]
    (B : Module.Basis X R M) (n : ℕ) (b : Module.Basis (Letter d n) R L) :
    (tensorWordIso B).toLinearMap.comp ((TensorAlgebra.ι R).comp (letterInTotal d B n b)) =
      letterWord d n b := by
  apply b.ext
  intro i
  have he : letterInTotal d B n b (b i)=B i.val := by simp [letterInTotal]
  change tensorWordIso B (TensorAlgebra.ι R (letterInTotal d B n b (b i)))=_
  rw [he,tensorWordIso_ι_basis,letterWord_basis]


/-- Apply the actual quotient map to the actual generator inclusion
in the native TensorAlgebra, keeping the homogeneous codomain. -/
def tensorLetterQuotient {L : Type} [AddCommGroup L] [Module R L]
    (B : Module.Basis X R M) (n : ℕ) (b : Module.Basis (Letter d n) R L)
    (q₀ : TensorAlgebra R M →ₐ[R] Q)
    (graded : ∀ i t, tensorWordIso B t ∈ HomGrade R d i → q₀ t ∈ h i) :
    L →ₗ[R] h n :=
  (q₀.toLinearMap.comp ((TensorAlgebra.ι R).comp (letterInTotal d B n b))).codRestrict _
    (fun v => by
      apply graded
      have he := congrArg (fun f : L →ₗ[R] NativeWords R X => f v)
        (tensorWordIso_ι_letter d B n b)
      change tensorWordIso B (TensorAlgebra.ι R (letterInTotal d B n b v)) =
        letterWord d n b v at he
      change tensorWordIso B (TensorAlgebra.ι R (letterInTotal d B n b v)) ∈ HomGrade R d n
      rw [he]
      exact letterWord_homogeneous d n b v)

/-- Literal arity-one strictness before transport: differential maps
the images of degree >= 2 letters into letter images in the next lower
homological degree. This is the finite-relevant global fragment of
KPW Definition 5.1.3, with no preselected low-resolution projection. -/
def TensorUnaryClosure (B : Module.Basis X R M)
    (q₀ : TensorAlgebra R M →ₐ[R] Q)
    (graded : ∀ i t, tensorWordIso B t ∈ HomGrade R d i → q₀ t ∈ h i)
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
    (b : ∀ n, Module.Basis (Letter d n) R (G n))
    (δ : ∀ n, h (n+1) →ₗ[R] h n) : Prop :=
  ∀ n, 1≤n → ∀ v : G (n+1), ∃ w : G n,
    δ n (tensorLetterQuotient d h B (n+1) (b (n+1)) q₀ graded v) =
      tensorLetterQuotient d h B n (b n) q₀ graded w

theorem transported_letter_eq {L : Type} [AddCommGroup L] [Module R L]
    (B : Module.Basis X R M) (n : ℕ) (b : Module.Basis (Letter d n) R L)
    (W : Submodule R (M ⊗[R] M)) (q₀ : TensorAlgebra R M →ₐ[R] Q)
    (onto : Function.Surjective q₀)
    (kernel : ∀ t,q₀ t=0 ↔ t ∈ TwoSidedIdeal.span (W.map (tensorTwo (R:=R)) : Set _))
    (graded : ∀ i t, tensorWordIso B t ∈ HomGrade R d i → q₀ t ∈ h i)
    (v : L) :
    letterQuotient d n h (transportTensorQuotient d h B W q₀ onto kernel graded) b v =
      tensorLetterQuotient d h B n b q₀ graded v := by
  apply Subtype.ext
  change q₀ ((tensorWordIso B).symm (letterWord d n b v)) =
    q₀ (TensorAlgebra.ι R (letterInTotal d B n b v))
  have he := congrArg (fun f : L →ₗ[R] NativeWords R X => f v)
    (tensorWordIso_ι_letter d B n b)
  change tensorWordIso B (TensorAlgebra.ι R (letterInTotal d B n b v)) =
    letterWord d n b v at he
  rw [← he,AlgEquiv.symm_apply_apply]

theorem tensor_unary_transport (B : Module.Basis X R M)
    (W : Submodule R (M ⊗[R] M)) (q₀ : TensorAlgebra R M →ₐ[R] Q)
    (onto : Function.Surjective q₀)
    (kernel : ∀ t,q₀ t=0 ↔ t ∈ TwoSidedIdeal.span (W.map (tensorTwo (R:=R)) : Set _))
    (graded : ∀ i t, tensorWordIso B t ∈ HomGrade R d i → q₀ t ∈ h i)
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
    (b : ∀ n, Module.Basis (Letter d n) R (G n))
    (δ : ∀ n, h (n+1) →ₗ[R] h n)
    (strict : TensorUnaryClosure d h B q₀ graded G b δ) :
    GlobalUnaryClosure d h (transportTensorQuotient d h B W q₀ onto kernel graded) G b δ := by
  intro n hn v
  obtain ⟨w,hw⟩ := strict n hn v
  refine ⟨w,?_⟩
  rw [transported_letter_eq d h B (n+1) (b (n+1)) W q₀ onto kernel graded v,
    transported_letter_eq d h B n (b n) W q₀ onto kernel graded w]
  exact hw

end P032Taylor
