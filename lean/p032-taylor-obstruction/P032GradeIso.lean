/-
Convert the literal homogeneous word-index bijections into linear
equivalences with the actual degree submodules of the native word algebra.
This is independent of any proposed A-infinity product.
-/
module
public import P032PositiveWords
public import P032StrictProjection
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R X : Type} [CommRing R]
variable {U V W : Type} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

abbrev HomGrade (R : Type) [CommRing R] (d : X → ℕ) (n : ℕ) :=
  AddMonoidAlgebra.gradeBy R (wordDegreeHom d) n

def gradeCoeffs (d : X → ℕ) (n : ℕ) :
    HomGrade R d n ≃ₗ[R] Finsupp.supported R R {w : WordKey X | wordDegree d w = n} where
  toFun z := ⟨z.val.coeff,z.property⟩
  invFun z := ⟨AddMonoidAlgebra.ofCoeff z.val,z.property⟩
  left_inv z := by apply Subtype.ext; exact AddMonoidAlgebra.coeffEquiv.symm_apply_apply z.val
  right_inv z := by apply Subtype.ext; exact AddMonoidAlgebra.coeffEquiv.apply_symm_apply z.val
  map_add' a b := rfl
  map_smul' a b := rfl

def gradeFinsupp (d : X → ℕ) (n : ℕ) :
    HomGrade R d n ≃ₗ[R] (HomWord d n →₀ R) :=
  (gradeCoeffs d n).trans (Finsupp.supportedEquivFinsupp (R:=R) _)

def degreeOneEquiv (d : X → ℕ) (hd : ∀ x, 0<d x) :
    Letter d 1 ≃ HomWord d 1 :=
  Equiv.ofBijective
    (fun a => ⟨Additive.ofMul (FreeMonoid.of a.val),by simp [wordDegree,a.property]⟩)
    ⟨(by
        intro a b h
        apply Subtype.ext
        apply FreeMonoid.of_injective
        exact congrArg (fun w : HomWord d 1 => w.val.toMul) h),
      (by
        intro w
        obtain ⟨a,he,ha⟩ := degree_one_shape d hd w.val w.property
        refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
        change Additive.ofMul (FreeMonoid.of a)=w.val
        exact congrArg Additive.ofMul he.symm)⟩

def gradeOneIso (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U) :
    U ≃ₗ[R] HomGrade R d 1 :=
  b₁.repr.trans ((Finsupp.lcongr (degreeOneEquiv d hd) (LinearEquiv.refl R R)).trans
    (gradeFinsupp d 1).symm)

def gradeTwoIso (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U)
    (b₂ : Module.Basis (Letter d 2) R V) :
    Words₂ R U V ≃ₗ[R] HomGrade R d 2 :=
  (b₂.prod (b₁.tensorProduct b₁)).repr.trans
    ((Finsupp.lcongr (degreeTwoEquiv d hd) (LinearEquiv.refl R R)).trans
      (gradeFinsupp d 2).symm)

def gradeThreeIso (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U)
    (b₂ : Module.Basis (Letter d 2) R V)
    (b₃ : Module.Basis (Letter d 3) R W) :
    Words₃ R U V W ≃ₗ[R] HomGrade R d 3 :=
  (b₃.prod ((b₁.tensorProduct (b₂.prod (b₁.tensorProduct b₁))).prod
    (b₂.tensorProduct b₁))).repr.trans
    ((Finsupp.lcongr (degreeThreeEquiv d hd) (LinearEquiv.refl R R)).trans
      (gradeFinsupp d 3).symm)


theorem gradeFinsupp_symm_single (d : X → ℕ) (n : ℕ) (w : HomWord d n) :
    ((gradeFinsupp (R:=R) d n).symm (Finsupp.single w 1)).val =
      AddMonoidAlgebra.single w.val (1:R) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  change ((Finsupp.supportedEquivFinsupp (R:=R)
    {w : WordKey X | wordDegree d w = n}).symm (Finsupp.single w 1)).val =
      Finsupp.single w.val 1
  exact Finsupp.supportedEquivFinsupp_symm_single {w : WordKey X | wordDegree d w = n} w 1

def wordEmbedOne (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U) :
    U →ₗ[R] AddMonoidAlgebra R (WordKey X) :=
  (HomGrade R d 1).subtype.comp (gradeOneIso d hd b₁).toLinearMap

def wordEmbedTwo (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U)
    (b₂ : Module.Basis (Letter d 2) R V) :
    Words₂ R U V →ₗ[R] AddMonoidAlgebra R (WordKey X) :=
  (HomGrade R d 2).subtype.comp (gradeTwoIso d hd b₁ b₂).toLinearMap

def wordEmbedThree (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U)
    (b₂ : Module.Basis (Letter d 2) R V)
    (b₃ : Module.Basis (Letter d 3) R W) :
    Words₃ R U V W →ₗ[R] AddMonoidAlgebra R (WordKey X) :=
  (HomGrade R d 3).subtype.comp (gradeThreeIso d hd b₁ b₂ b₃).toLinearMap

theorem wordEmbedOne_basis (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U) (i : Letter d 1) :
    wordEmbedOne d hd b₁ (b₁ i) = AddMonoidAlgebra.single
      (Additive.ofMul (FreeMonoid.of i.val)) 1 := by
  change ((gradeFinsupp (R:=R) d 1).symm
    (Finsupp.lcongr (degreeOneEquiv d hd) (LinearEquiv.refl R R) (b₁.repr (b₁ i)))).val = _
  rw [Module.Basis.repr_self,Finsupp.lcongr_single]
  exact gradeFinsupp_symm_single d 1 (degreeOneEquiv d hd i)

theorem wordEmbedTwo_basis (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U) (b₂ : Module.Basis (Letter d 2) R V)
    (i : Letter d 2 ⊕ (Letter d 1 × Letter d 1)) :
    wordEmbedTwo d hd b₁ b₂ ((b₂.prod (b₁.tensorProduct b₁)) i) =
      AddMonoidAlgebra.single (degreeTwoKey d i).val 1 := by
  change ((gradeFinsupp (R:=R) d 2).symm
    (Finsupp.lcongr (degreeTwoEquiv d hd) (LinearEquiv.refl R R)
      ((b₂.prod (b₁.tensorProduct b₁)).repr ((b₂.prod (b₁.tensorProduct b₁)) i)))).val = _
  rw [Module.Basis.repr_self,Finsupp.lcongr_single]
  exact gradeFinsupp_symm_single d 2 (degreeTwoEquiv d hd i)

theorem wordEmbedThree_basis (d : X → ℕ) (hd : ∀ x, 0<d x)
    (b₁ : Module.Basis (Letter d 1) R U) (b₂ : Module.Basis (Letter d 2) R V)
    (b₃ : Module.Basis (Letter d 3) R W) (i : DegreeThreeIndex d) :
    wordEmbedThree d hd b₁ b₂ b₃
      ((b₃.prod ((b₁.tensorProduct (b₂.prod (b₁.tensorProduct b₁))).prod
        (b₂.tensorProduct b₁))) i) =
      AddMonoidAlgebra.single (degreeThreeKey d i).val 1 := by
  let b := b₃.prod ((b₁.tensorProduct (b₂.prod (b₁.tensorProduct b₁))).prod
        (b₂.tensorProduct b₁))
  change ((gradeFinsupp (R:=R) d 3).symm
    (Finsupp.lcongr (degreeThreeEquiv d hd) (LinearEquiv.refl R R)
      (b.repr (b i)))).val = _
  rw [Module.Basis.repr_self,Finsupp.lcongr_single]
  exact gradeFinsupp_symm_single d 3 (degreeThreeEquiv d hd i)

end P032Taylor
