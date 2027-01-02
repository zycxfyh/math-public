/-
Letter inclusion in all homological degrees of the native word algebra.
The full unary preservation condition is imposed on these actual images,
not on the previously defined low-resolution WordData.
-/
module
public import P032GradedQuotient

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R X Q L U V W : Type} [CommRing R] [Ring Q] [Algebra R Q]
  [AddCommGroup L] [Module R L] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable (d : X → ℕ) (n : ℕ)

def letterWord (b : Module.Basis (Letter d n) R L) :
    L →ₗ[R] NativeWords R X :=
  (Finsupp.linearCombination R (fun i : Letter d n =>
    AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i.val)) 1)).comp b.repr.toLinearMap

theorem letterWord_basis (b : Module.Basis (Letter d n) R L) (i : Letter d n) :
    letterWord d n b (b i) =
      AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i.val)) 1 := by
  simp [letterWord]

theorem letterWord_homogeneous (b : Module.Basis (Letter d n) R L) (x : L) :
    letterWord d n b x ∈ HomGrade R d n := by
  let f := letterWord d n b
  have h : (GradedAlgebra.proj (homGradeFamily R d) n).comp f = f := by
    apply b.ext
    intro i
    change GradedAlgebra.proj (homGradeFamily R d) n (f (b i)) = f (b i)
    have hb := letterWord_basis d n b i
    change f (b i)=_ at hb
    rw [hb]
    apply grade_project_same
    have hdeg : wordDegreeHom d (Additive.ofMul (FreeMonoid.of i.val)) = n := by
      change wordDegree d (Additive.ofMul (FreeMonoid.of i.val)) = n
      simpa [wordDegree] using i.property
    simpa only [hdeg] using
      (AddMonoidAlgebra.single_mem_gradeBy (wordDegreeHom d)
        (Additive.ofMul (FreeMonoid.of i.val)) (1:R))
  have he := congrArg (fun l : L →ₗ[R] NativeWords R X => l x) h
  change GradedAlgebra.proj (homGradeFamily R d) n (f x)=f x at he
  change f x ∈ _
  rw [← he,GradedAlgebra.proj_apply]
  exact (DirectSum.decompose (homGradeFamily R d) (f x) n).property

def letterGrade (b : Module.Basis (Letter d n) R L) :
    L →ₗ[R] HomGrade R d n :=
  (letterWord d n b).codRestrict _ (letterWord_homogeneous d n b)

variable (h : ℕ → Submodule R Q) [GradedAlgebra h]
variable {I : TwoSidedIdeal (NativeWords R X)}
variable (q : GradedQuotient (homGradeFamily R d) h I)

def letterQuotient (b : Module.Basis (Letter d n) R L) :
    L →ₗ[R] h n :=
  (q.onGrade n).comp (letterGrade d n b)

variable (hd : ∀ x, 0<d x)
variable (b₁ : Module.Basis (Letter d 1) R U)
variable (b₂ : Module.Basis (Letter d 2) R V)
variable (b₃ : Module.Basis (Letter d 3) R W)

theorem letterTwo_eq :
    letterWord d 2 b₂ = (wordEmbedTwo d hd b₁ b₂).comp
      (LinearMap.inl R V (U ⊗[R] U)) := by
  apply b₂.ext
  intro i
  rw [letterWord_basis]
  have he := wordEmbedTwo_basis d hd b₁ b₂ (.inl i)
  rw [Module.Basis.prod_apply] at he
  exact he.symm

theorem letterThree_eq :
    letterWord d 3 b₃ =
      (wordEmbedThree d hd b₁ b₂ b₃).comp
        (LinearMap.inl R W (FromOne R U V × (V ⊗[R] U))) := by
  apply b₃.ext
  intro i
  rw [letterWord_basis]
  have he := wordEmbedThree_basis d hd b₁ b₂ b₃ (.inl i)
  rw [Module.Basis.prod_apply] at he
  exact he.symm

/-- For a family of actual generator modules, strictness in arity one
is this global containment condition on the differential. The n=2
instance is exactly degree 3 to degree 2, but is not a separate
assumption on competing low presentations. -/
def GlobalUnaryClosure
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
    (b : ∀ n, Module.Basis (Letter d n) R (G n))
    (δ : ∀ n, h (n+1) →ₗ[R] h n) : Prop :=
  ∀ n, 1≤n → ∀ v : G (n+1), ∃ w : G n,
    δ n (letterQuotient d (n+1) h q (b (n+1)) v)=letterQuotient d n h q (b n) w

end P032Taylor
