/-
For a surjective local quotient the degree-zero resolution module is rank
one. The actual length-zero projection of the tensor quotient supplies
a scalar retraction, and the length-one projection detects every degree
zero basis letter. Thus a nonzero degree-zero letter is impossible.
-/
module
public import P032GradedQuotient
public import P032NoZeroLetters

@[expose] public section
noncomputable section
namespace P032Taylor
open DirectSum

variable {R X Q : Type} [CommRing R] [Nontrivial R] [Ring Q] [Algebra R Q]
variable (d : X → ℕ)
variable (h : ℕ → Submodule R Q) [GradedAlgebra h]
variable (rel : Submodule R (NativeWords R X))
variable (hr : rel ≤ lengthGrade R X 2)

include hr

theorem lengthZero_vanish_ideal (x : NativeWords R X)
    (hx : x ∈ TwoSidedIdeal.span (rel : Set (NativeWords R X))) :
    GradedAlgebra.proj (lengthGrade R X) 0 x=0 := by
  let f := GradedRing.projZeroRingHom (lengthGrade R X)
  have hi : TwoSidedIdeal.span (rel : Set (NativeWords R X)) ≤
      (⊥ : TwoSidedIdeal (NativeWords R X)).comap f := by
    apply TwoSidedIdeal.span_le.mpr
    intro y hy
    change y ∈ (⊥ : TwoSidedIdeal (NativeWords R X)).comap f
    rw [TwoSidedIdeal.mem_comap,TwoSidedIdeal.mem_bot]
    change GradedAlgebra.proj (lengthGrade R X) 0 y=0
    exact grade_project_ne _ (hr hy) (by decide : 2≠0)
  have hh := hi hx
  rw [TwoSidedIdeal.mem_comap,TwoSidedIdeal.mem_bot] at hh
  exact hh

omit hr

variable (q : GradedQuotient (homGradeFamily R d) h
  (TwoSidedIdeal.span (rel : Set (NativeWords R X))))

def coeffAtZero : NativeWords R X →ₗ[R] R where
  toFun x := x.coeff 0
  map_add' a b := rfl
  map_smul' r a := rfl

def constantOnGrade : HomGrade R d 0 →ₗ[R] R :=
  (coeffAtZero (R:=R) (X:=X)).comp
    ((GradedAlgebra.proj (lengthGrade R X) 0).comp (HomGrade R d 0).subtype)

include hr

def descendedConstant : h 0 →ₗ[R] R :=
  (q.onGrade 0).liftOfSurjective (q.onGrade_surjective 0)
    ⟨constantOnGrade d,(by
      intro x hx
      have hi := (q.onGrade_kernel 0 x).mp hx
      change (constantOnGrade d x)=0
      change (coeffAtZero (GradedAlgebra.proj (lengthGrade R X) 0 x.val))=0
      rw [lengthZero_vanish_ideal rel hr _ hi,map_zero])⟩

omit hr

def scalarInGrade : R →ₗ[R] HomGrade R d 0 :=
  (Algebra.linearMap R (NativeWords R X)).codRestrict _ (by
    intro r
    change AddMonoidAlgebra.single 0 r ∈ HomGrade R d 0
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _)

def scalarInQuotient : R →ₗ[R] h 0 :=
  (q.onGrade 0).comp (scalarInGrade d)

include hr

theorem constant_scalar (r : R) :
    descendedConstant d h rel hr q (scalarInQuotient d h rel q r)=r := by
  unfold descendedConstant scalarInQuotient
  rw [LinearMap.comp_apply,LinearMap.equivOfSurjective_apply]
  change (coeffAtZero (GradedAlgebra.proj (lengthGrade R X) 0
    (AddMonoidAlgebra.single 0 r)))=r
  have hs : AddMonoidAlgebra.single 0 r ∈ lengthGrade R X 0 :=
    AddMonoidAlgebra.single_mem_gradeBy (wordLengthHom (X:=X)) 0 r
  rw [grade_project_same _ hs]
  change (AddMonoidAlgebra.single (0 : WordKey X) r).coeff 0 = r
  simp [AddMonoidAlgebra.coeff_single]

include q

/-- A strictly Koszul candidate resolution for a surjective local map has
a rank-one degree-zero module. Consequently all alphabet degrees are
strictly positive, derived here from the actual homogeneous quotient. -/
theorem alphabet_positive (e₀ : h 0 ≃ₗ[R] R) (a : X) : 0<d a := by
  by_contra ha
  have hd : d a=0 := by omega
  let t : HomGrade R d 0 :=
    ⟨AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of a)) 1,
      by
        have he : wordDegreeHom d (Additive.ofMul (FreeMonoid.of a)) = 0 := by
          change wordDegree d (Additive.ofMul (FreeMonoid.of a)) = 0
          simpa [wordDegree] using hd
        simpa only [he] using
        (AddMonoidAlgebra.single_mem_gradeBy (wordDegreeHom d)
          (Additive.ofMul (FreeMonoid.of a)) (1:R))⟩
  obtain ⟨r,he⟩ := scalar_split_surjective e₀ (scalarInQuotient d h rel q)
    (descendedConstant d h rel hr q) (constant_scalar d h rel hr q)
    (q.onGrade 0 t)
  have hz : q.q (t.val - (scalarInGrade d r).val)=0 := by
    rw [map_sub]
    have he' := congrArg Subtype.val he
    change q.q (scalarInGrade d r).val=q.q t.val at he'
    rw [he',sub_self]
  have hi := (q.kernel _).mp hz
  have hp := (quadratic_ideal_projections (lengthGrade R X) rel hr
    lengthGrade_zero_scalar hi).1
  rw [map_sub,grade_project_same _ (show t.val ∈ lengthGrade R X 1 from
      AddMonoidAlgebra.single_mem_gradeBy (wordLengthHom (X:=X))
        (Additive.ofMul (FreeMonoid.of a)) (1:R)),
    grade_project_ne _ (show (scalarInGrade d r).val ∈ lengthGrade R X 0 from
      AddMonoidAlgebra.single_mem_gradeBy (wordLengthHom (X:=X)) 0 r)
      (by decide : 0≠1),sub_zero] at hp
  exact one_ne_zero ((AddMonoidAlgebra.single_eq_zero).mp hp)

end P032Taylor
