/-
UNCOMPILED source semantics adapter. KPW Def.5.1.3 states m₁(V≥2)⊆V,
not that the provided witness already lies in degree n. Use the actual
global tensor generator inclusion, whole generator module, and actual
quotient grade projection to derive the degree-specific witness.
-/
module
public import P032OriginalGlobalStrict
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section
noncomputable section
namespace P032Taylor.SourceStrict
open Origin DirectSum
open scoped TensorProduct

variable {Q X M : Type} [Ring Q] [Algebra L Q]
  [AddCommGroup M] [Module L M]
variable (h : ℕ → Submodule L Q) [GradedAlgebra h]
variable (p : GlobalData h)
variable (d : X → ℕ) (B₀ : Module.Basis X L M)
variable (q₀ : TensorAlgebra L M →ₐ[L] Q)

/-- The literal unary source condition, with no preselected output grade.
The coefficient condition is exactly membership of V≥2 relative to any
homogeneous basis of the graded generator module. -/
def GlobalUnarySource : Prop :=
  ∀ v : M, (∀ i : X, d i<2 → B₀.repr v i=0) →
    ∃ w : M, p.diff (q₀ (TensorAlgebra.ι L v))=q₀ (TensorAlgebra.ι L w)

variable {G : Type} [AddCommGroup G] [Module L G]

theorem letterInTotal_on_basis (n : ℕ) (b : Module.Basis (Letter d n) L G)
    (i : Letter d n) : letterInTotal d B₀ n b (b i)=B₀ i.val := by
  simp [letterInTotal]

theorem letterInTotal_high (n : ℕ) (hn : 2≤n)
    (b : Module.Basis (Letter d n) L G) (v : G) (i : X) (hi : d i<2) :
    B₀.repr (letterInTotal d B₀ n b v) i=0 := by
  classical
  let C := (B₀.coord i).comp (letterInTotal d B₀ n b)
  have he : C=0 := by
    apply b.ext
    intro j
    change B₀.coord i (letterInTotal d B₀ n b (b j))=0
    rw [letterInTotal_on_basis]
    have hj : j.val ≠ i := by
      intro e
      have hdeg : d j.val=n := j.property
      rw [e] at hdeg
      omega
    simp [Module.Basis.coord_apply,B₀.repr_self_apply,hj]
  have hh := congrArg (fun f : G →ₗ[L] L => f v) he
  simpa [C,Module.Basis.coord_apply] using hh

/-- Select all degree-n coefficients in the original full generator
module and reconstruct the degree-n generator module. -/
def selectLetter (n : ℕ) (b : Module.Basis (Letter d n) L G) : M →ₗ[L] G :=
  (Finsupp.linearCombination L (fun i : X =>
    if hi : d i=n then b ⟨i,hi⟩ else 0)).comp B₀.repr.toLinearMap

theorem selectLetter_on_basis (n : ℕ) (b : Module.Basis (Letter d n) L G)
    (i : X) : selectLetter d B₀ n b (B₀ i)=
      if hi : d i=n then b ⟨i,hi⟩ else 0 := by
  simp [selectLetter]

/-- Degree projection of a length-one word in the actual tensor/word
algebra is exactly the word of the selected degree-n generator. -/
theorem project_single_letter (n : ℕ) (b : Module.Basis (Letter d n) L G)
    (v : M) :
    GradedAlgebra.proj (homGradeFamily L d) n
      (tensorWordIso B₀ (TensorAlgebra.ι L v))=
      letterWord d n b (selectLetter d B₀ n b v) := by
  let f := (tensorWordIso B₀).toLinearMap.comp (TensorAlgebra.ι L)
  have he : (GradedAlgebra.proj (homGradeFamily L d) n).comp f =
      (letterWord d n b).comp (selectLetter d B₀ n b) := by
    apply B₀.ext
    intro i
    change GradedAlgebra.proj (homGradeFamily L d) n
      (tensorWordIso B₀ (TensorAlgebra.ι L (B₀ i))) =
        letterWord d n b (selectLetter d B₀ n b (B₀ i))
    rw [tensorWordIso_ι_basis,selectLetter_on_basis]
    have hg : AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i)) (1:L)
        ∈ HomGrade L d (d i) := by
      have hd : wordDegreeHom d (Additive.ofMul (FreeMonoid.of i)) = d i := by
        change wordDegree d (Additive.ofMul (FreeMonoid.of i)) = d i
        simp [wordDegree]
      simpa only [hd] using
        (AddMonoidAlgebra.single_mem_gradeBy (wordDegreeHom d)
          (Additive.ofMul (FreeMonoid.of i)) (1:L))
    by_cases hi : d i=n
    · rw [dif_pos hi,letterWord_basis,grade_project_same _ (show
        AddMonoidAlgebra.single (Additive.ofMul (FreeMonoid.of i)) (1:L)
          ∈ HomGrade L d n from hi ▸ hg)]
    · rw [dif_neg hi,map_zero,grade_project_ne _ hg hi]
  exact congrArg (fun law : M →ₗ[L] NativeWords L X => law v) he

variable (W₀ : Submodule L (M ⊗[L] M))
variable (onto : Function.Surjective q₀)
variable (kernel : ∀ t,q₀ t=0 ↔ t ∈ TwoSidedIdeal.span
  (W₀.map (tensorTwo (R:=L)) : Set _))
variable (graded : ∀ n t, tensorWordIso B₀ t ∈ HomGrade L d n → q₀ t ∈ h n)

include W₀ onto kernel

/-- The original source condition supplies the correctly graded unary
closure by projecting its arbitrary output. No injectivity, splitting
of W, or vanishing higher operations is additionally assumed. -/
theorem globalUnarySource_restrict
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module L (G n)]
    (b : ∀ n, Module.Basis (Letter d n) L (G n))
    (source : GlobalUnarySource h p d B₀ q₀) :
    TensorUnaryClosure d h B₀ q₀ graded G b p.step := by
  intro n hn v
  let a := letterInTotal d B₀ (n+1) (b (n+1)) v
  obtain ⟨w,hw⟩ := source a (fun i hi =>
    letterInTotal_high d B₀ (n+1) (by omega) (b (n+1)) v i hi)
  let w' := selectLetter d B₀ n (b n) w
  let q := transportTensorQuotient d h B₀ W₀ q₀ onto kernel graded
  have hq (t : TensorAlgebra L M) : q.q (tensorWordIso B₀ t)=q₀ t := by
    simp [q,transportTensorQuotient]
  refine ⟨w',?_⟩
  apply Subtype.ext
  change p.diff (q₀ (TensorAlgebra.ι L a)) =
    q₀ (TensorAlgebra.ι L (letterInTotal d B₀ n (b n) w'))
  have hg : p.diff (q₀ (TensorAlgebra.ι L a)) ∈ h n :=
    p.diffDegree n (tensorLetterQuotient d h B₀ (n+1) (b (n+1)) q₀ graded v)
  calc
    p.diff (q₀ (TensorAlgebra.ι L a)) =
        GradedAlgebra.proj h n (p.diff (q₀ (TensorAlgebra.ι L a))) :=
      (grade_project_same h hg).symm
    _ = GradedAlgebra.proj h n (q₀ (TensorAlgebra.ι L w)) := by rw [hw]
    _ = q.q (GradedAlgebra.proj (homGradeFamily L d) n
        (tensorWordIso B₀ (TensorAlgebra.ι L w))) := by
      rw [← hq (TensorAlgebra.ι L w)]
      exact q.commute_project n (tensorWordIso B₀ (TensorAlgebra.ι L w))
    _ = q.q (letterWord d n (b n) w') := by
      exact congrArg q.q (project_single_letter d B₀ n (b n) w)
    _ = q₀ (TensorAlgebra.ι L (letterInTotal d B₀ n (b n) w')) := by
      have hh := congrArg (fun map : G n →ₗ[L] NativeWords L X => map w')
        (tensorWordIso_ι_letter d B₀ n (b n))
      change tensorWordIso B₀ (TensorAlgebra.ι L (letterInTotal d B₀ n (b n) w')) =
        letterWord d n (b n) w' at hh
      rw [← hh,hq]

include graded

/-- Full source unary, rather than externally supplied degree-n output
conditions, is now the input to the original-facing exclusion. -/
theorem no_original_global_strict_presentation
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module L (G n)]
    (b : ∀ n, Module.Basis (Letter d n) L (G n))
    (source : GlobalUnarySource h p d B₀ q₀) : False :=
  no_global_strict_presentation p d B₀ W₀ q₀ onto kernel graded G b
    (globalUnarySource_restrict h p d B₀ q₀ W₀ onto kernel graded G b source)

omit W₀ onto kernel graded

/-- The choice of X,d,G,b above is automatic for every externally
graded free generator module: take the disjoint union of degreewise
basis indices. No additional splitting assumption on relations W. -/
def sigmaDegree (I : ℕ → Type) : (Σ n, I n) → ℕ := Sigma.fst

def sigmaLetterEquiv (I : ℕ → Type) (n : ℕ) :
    Letter (sigmaDegree I) n ≃ I n where
  toFun i := i.property ▸ i.val.2
  invFun i := ⟨⟨n,i⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,i⟩,hj⟩; cases hj; rfl
  right_inv _ := rfl

variable (I V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module L (V n)]
variable (bases : ∀ n, Module.Basis (I n) L (V n))

def sigmaTotalBasis : Module.Basis (Σ n,I n) L (⨁ n,V n) :=
  DFinsupp.basis bases

def sigmaHomogeneousBasis (n : ℕ) : Module.Basis (Letter (sigmaDegree I) n) L (V n) :=
  (bases n).reindex (sigmaLetterEquiv I n).symm

/-- The homogeneous coordinate map is the original degree summand
inclusion, not a newly assumed independent splitting. -/
theorem sigmaTotalBasis_single (n : ℕ) (i : I n) :
    sigmaTotalBasis I V bases ⟨n,i⟩ = DFinsupp.single n (bases n i) := by
  apply (sigmaTotalBasis I V bases).repr.injective
  simp [sigmaTotalBasis,DFinsupp.basis]

theorem sigmaHomogeneousBasis_inclusion (n : ℕ) (v : V n) :
    letterInTotal (sigmaDegree I) (sigmaTotalBasis I V bases) n
      (sigmaHomogeneousBasis I V bases n) v = DFinsupp.single n v := by
  let b := sigmaHomogeneousBasis I V bases n
  have he : letterInTotal (sigmaDegree I) (sigmaTotalBasis I V bases) n b =
      DFinsupp.lsingle n := by
    apply b.ext
    intro j
    rw [letterInTotal_on_basis]
    rcases j with ⟨⟨m,i⟩,hm⟩
    cases hm
    rw [sigmaTotalBasis_single,DFinsupp.lsingle_apply]
    change DFinsupp.single m (bases m i) = DFinsupp.single m (((bases m).reindex (sigmaLetterEquiv I m).symm) ⟨⟨m,i⟩,rfl⟩)
    rw [Module.Basis.reindex_apply]
    rfl
  exact congrArg (fun map : V n →ₗ[L] (⨁ i,V i) => map v) he

end P032Taylor.SourceStrict
