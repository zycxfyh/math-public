/-
UNCOMPILED candidate, source-facing P032 negative bridge.
KPW v1 §§4.5.1–2, 5.1.2–3; BCLP Thm 7.1(ii), Def 7.3.
All-degree relevant data, not preselected low-degree maps. Higher arity
strictness is omitted intentionally: ruling out this weaker condition rules
out every original strict presentation. No general A-infinity library.
-/
module
public import P032StrictRational

@[expose] public section
noncomputable section
namespace P032Taylor.SourceStrict
open Origin IsLocalRing DirectSum
open scoped TensorProduct

abbrev L := Origin.Local
abbrev K := ResidueField L

variable {Q : Type} [Ring Q] [Algebra L Q]
variable (h : ℕ → Submodule L Q) [GradedAlgebra h]

/-- Relevant global fragment of a connected, degreewise finite free minimal
resolution with its degree-zero m₂ and degree-minus-one m₁.  The
augmentation is only assumed linear, exact and onto; even its normalization
relative to the ordinary tensor-algebra unit will be derived. The global
tensor-base-change equation is BCLP 7.1(ii), not multiplication over L. -/
structure GlobalData where
  diff : Q →ₗ[L] Q
  binary : Q →ₗ[L] Q →ₗ[L] Q
  diffDegree : ∀ n (a : h (n+1)), diff a.val ∈ h n
  diffZero : ∀ a : h 0, diff a.val=0
  binaryDegree : ∀ i j (a : h i) (b : h j), binary a.val b.val ∈ h (i+j)
  stasheffTwo : ∀ i j (a : h i) (b : h j),
    diff (binary a.val b.val) =
      binary (diff a.val) b.val + ((-1:L)^i) • binary a.val (diff b.val)
  sameResidue : ∀ a b : Q,
    (1:K) ⊗ₜ[L] binary a b = (1:K) ⊗ₜ[L] (a*b)
  rankZero : Nonempty (h 0 ≃ₗ[L] L)
  freeDegree : ∀ n, Module.Free L (h n)
  finiteDegree : ∀ n, Module.Finite L (h n)
  exactPositive : ∀ n (a : h (n+1)), diff a.val=0 ↔
    ∃ b : h (n+2), diff b.val=a.val
  minimal : ∀ n (a : h (n+1)),
    (⟨diff a.val,diffDegree n a⟩ : h n) ∈ maximalIdeal L • (⊤ : Submodule L (h n))
  augmentation : h 0 →ₗ[L] Origin.Target
  augmentationSurj : Function.Surjective augmentation
  augmentationExact : ∀ a : h 0, augmentation a=0 ↔
    ∃ b : h 1, diff b.val=a.val

variable {h} (p : GlobalData h)

def GlobalData.step (n : ℕ) : h (n+1) →ₗ[L] h n :=
  (p.diff.comp (h (n+1)).subtype).codRestrict _ (p.diffDegree n)

@[simp] theorem step_val (n : ℕ) (a : h (n+1)) :
    (p.step n a).val=p.diff a.val := rfl

def GlobalData.bideg (i j : ℕ) : h i →ₗ[L] h j →ₗ[L] h (i+j) where
  toFun a := ((p.binary a.val).comp (h j).subtype).codRestrict _
    (p.binaryDegree i j a)
  map_add' a b := by
    ext v
    simp <;> rfl
  map_smul' r a := by
    ext v
    simp <;> rfl

@[simp] theorem bideg_val (i j : ℕ) (a : h i) (b : h j) :
    (p.bideg i j a b).val=p.binary a.val b.val := rfl

theorem GlobalData.step_exact (n : ℕ) (a : h (n+1)) :
    p.step n a=0 ↔ ∃ b : h (n+2), p.step (n+1) b=a := by
  constructor
  · intro ha
    obtain ⟨b,hb⟩ := (p.exactPositive n a).mp (by
      simpa using congrArg Subtype.val ha)
    exact ⟨b,Subtype.ext hb⟩
  · rintro ⟨b,hb⟩
    apply Subtype.ext
    exact (p.exactPositive n a).mpr ⟨b,congrArg Subtype.val hb⟩

/-- Internal grading supplies an actual retraction, so no flatness of the
residue field is used to restrict a total-algebra tensor equality. -/
def gradeRetraction (n : ℕ) : Q →ₗ[L] h n :=
  (GradedAlgebra.proj h n).codRestrict _ (fun x => by
    rw [GradedAlgebra.proj_apply]
    exact (DirectSum.decompose h x n).property)

theorem gradeRetraction_of_mem (n : ℕ) (a : h n) :
    gradeRetraction (h:=h) n a.val=a := by
  apply Subtype.ext
  exact grade_project_same h a.property

theorem GlobalData.residue_bideg (i j : ℕ) (a : h i) (b : h j) :
    (1:K) ⊗ₜ[L] p.bideg i j a b =
      (1:K) ⊗ₜ[L] gradedMul h a b := by
  have hh := congrArg
    (TensorProduct.map (LinearMap.id : K →ₗ[L] K) (gradeRetraction (h:=h) (i+j)))
    (p.sameResidue a.val b.val)
  have h₁ : gradeRetraction (h:=h) (i+j) (p.binary a.val b.val)=p.bideg i j a b :=
    gradeRetraction_of_mem (h:=h) _ (p.bideg i j a b)
  have h₂ : gradeRetraction (h:=h) (i+j) (a.val*b.val)=gradedMul h a b :=
    gradeRetraction_of_mem (h:=h) _ (gradedMul h a b)
  simpa [TensorProduct.map_tmul,h₁,h₂] using hh

abbrev dOne (e : h 0 ≃ₗ[L] L) : h 1 →ₗ[L] L :=
  e.toLinearMap.comp (p.step 0)

def GlobalData.prefix (e : h 0 ≃ₗ[L] L) :
    MinimalPrefix (R:=L) (A:=h 1) (B:=h 2) (C:=h 3) (D:=h 4) (dOne p e) (p.step 1) (p.step 2) (p.step 3) where
  exact₁ a := by
    change e (p.step 0 a)=0 ↔ _
    rw [← map_zero e,e.injective.eq_iff]
    exact p.step_exact 0 a
  exact₂ := p.step_exact 1
  exact₃ := p.step_exact 2
  minimal₂ := p.minimal 1
  minimal₃ := p.minimal 2
  minimal₄ := p.minimal 3

/-- Transport a binary restriction along linear maps. -/
def move₂ {A B C A' B' C' : Type}
    [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B]
    [AddCommGroup C] [Module L C] [AddCommGroup A'] [Module L A']
    [AddCommGroup B'] [Module L B'] [AddCommGroup C'] [Module L C']
    (m : A →ₗ[L] B →ₗ[L] C) (a : A' →ₗ[L] A)
    (b : B' →ₗ[L] B) (c : C →ₗ[L] C') : A' →ₗ[L] B' →ₗ[L] C' where
  toFun u := c.comp ((m (a u)).comp b)
  map_add' u v := by ext x; simp
  map_smul' r u := by ext x; simp

@[simp] theorem move₂_apply {A B C A' B' C' : Type}
    [AddCommGroup A] [Module L A] [AddCommGroup B] [Module L B]
    [AddCommGroup C] [Module L C] [AddCommGroup A'] [Module L A']
    [AddCommGroup B'] [Module L B'] [AddCommGroup C'] [Module L C']
    (m : A →ₗ[L] B →ₗ[L] C) (a : A' →ₗ[L] A)
    (b : B' →ₗ[L] B) (c : C →ₗ[L] C') (u : A') (v : B') :
    move₂ m a b c u v=c (m (a u) (b v)) := rfl

/-- The eight operations and seven identities are all now consequences of
the SAME total m₁, m₂, not independently supplied fields. -/
def GlobalData.arityTwo (e : h 0 ≃ₗ[L] L) :
    ArityTwoData (R:=L) (A:=h 1) (B:=h 2) (C:=h 3) (p.prefix e).beginning := by
  let m00 : L →ₗ[L] L →ₗ[L] L :=
    move₂ (A:=h 0) (B:=h 0) (C:=h 0) (A':=L) (B':=L) (C':=L) (p.bideg 0 0) e.symm.toLinearMap e.symm.toLinearMap e.toLinearMap
  let m01 : L →ₗ[L] h 1 →ₗ[L] h 1 :=
    move₂ (A:=h 0) (B:=h 1) (C:=h 1) (A':=L) (B':=h 1) (C':=h 1) (p.bideg 0 1) e.symm.toLinearMap LinearMap.id LinearMap.id
  let m10 : h 1 →ₗ[L] L →ₗ[L] h 1 :=
    move₂ (A:=h 1) (B:=h 0) (C:=h 1) (A':=h 1) (B':=L) (C':=h 1) (p.bideg 1 0) LinearMap.id e.symm.toLinearMap LinearMap.id
  let m02 : L →ₗ[L] h 2 →ₗ[L] h 2 :=
    move₂ (A:=h 0) (B:=h 2) (C:=h 2) (A':=L) (B':=h 2) (C':=h 2) (p.bideg 0 2) e.symm.toLinearMap LinearMap.id LinearMap.id
  let m20 : h 2 →ₗ[L] L →ₗ[L] h 2 :=
    move₂ (A:=h 2) (B:=h 0) (C:=h 2) (A':=h 2) (B':=L) (C':=h 2) (p.bideg 2 0) LinearMap.id e.symm.toLinearMap LinearMap.id
  refine ⟨m00,m01,m10,m02,m20,p.bideg 1 1,p.bideg 1 2,p.bideg 2 1,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro r a
    apply e.symm.injective
    apply Subtype.ext
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,dOne,p.diffZero (e.symm r)]
      using p.stasheffTwo 0 1 (e.symm r) a
  · intro a r
    apply e.symm.injective
    apply Subtype.ext
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,dOne,p.diffZero (e.symm r)]
      using p.stasheffTwo 1 0 a (e.symm r)
  · intro r b
    apply Subtype.ext
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,p.diffZero (e.symm r)]
      using p.stasheffTwo 0 2 (e.symm r) b
  · intro b r
    apply Subtype.ext
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,p.diffZero (e.symm r)]
      using p.stasheffTwo 2 0 b (e.symm r)
  · intro a a'
    apply Subtype.ext
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,dOne,sub_eq_add_neg]
      using p.stasheffTwo 1 1 a a'
  · intro a b
    apply Subtype.ext
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,dOne,sub_eq_add_neg]
      using p.stasheffTwo 1 2 a b
  · intro b a
    change p.step 2 (p.bideg 2 1 b a) = p.bideg 1 1 (p.step 1 b) a + p.bideg 2 0 b (e.symm (e (p.step 0 a)))
    apply Subtype.ext
    have hs := p.stasheffTwo 2 1 b a
    have he : (-1:L)^2=1 := neg_one_sq (R:=L)
    rw [he,one_smul] at hs
    simpa [m00,m01,m10,m02,m20,GlobalData.prefix,MinimalPrefix.beginning,dOne] using hs

/-- For any chosen scalar coordinate e, linearity plus surjectivity of the
actual degree-zero augmentation forces its scalar kernel to be the kernel
of the original quotient. No separate normalized unit assumption. -/
theorem GlobalData.augmentation_kernel (e : h 0 ≃ₗ[L] L) (r : L) :
    p.augmentation (e.symm r)=0 ↔ Origin.quotient r=0 := by
  have heq (t : L) :
      p.augmentation (e.symm t)=Origin.quotient t * p.augmentation (e.symm 1) := by
    have he : e.symm t=t • e.symm 1 := by
      rw [← map_smul]
      simp [smul_eq_mul]
    rw [he,map_smul]
    rfl
  obtain ⟨u,hu⟩ := p.augmentationSurj (1:Origin.Target)
  have hs : Origin.quotient (e u) * p.augmentation (e.symm 1)=1 := by
    rw [← heq,LinearEquiv.symm_apply_apply,hu]
  rw [heq]
  constructor
  · intro hr
    calc
      Origin.quotient r = Origin.quotient r * 1 := by simp
      _ = Origin.quotient r * (Origin.quotient (e u)*p.augmentation (e.symm 1)) := by rw [hs]
      _ = Origin.quotient (e u) * (Origin.quotient r*p.augmentation (e.symm 1)) := by rw [← mul_assoc,mul_comm (Origin.quotient r) (Origin.quotient (e u)),mul_assoc]
      _ = 0 := by rw [hr,mul_zero]
  · intro hr
    simp [hr]

theorem GlobalData.aug_prefix (e : h 0 ≃ₗ[L] L) (r : L) :
    Origin.quotient r=0 ↔ ∃ a : h 1, dOne p e a=r := by
  rw [← p.augmentation_kernel e r,p.augmentationExact]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    -- Use the exact degree-zero map, not an assumed normalization.
    change e (p.step 0 a)=r
    apply e.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext ha
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    have hh : p.step 0 a=e.symm r := by
      apply e.injective
      simpa [dOne] using ha
    exact congrArg Subtype.val hh

/-- Every full source presentation supplies the native homogeneous tensor
quotient, global m₁/m₂ above, and unary preservation. This verifies the
automatic restriction to the previously developed obstruction. -/
theorem no_global_strict_presentation
    {X M : Type} [AddCommGroup M] [Module L M]
    (d : X → ℕ) (B₀ : Module.Basis X L M)
    (W₀ : Submodule L (M ⊗[L] M))
    (q₀ : TensorAlgebra L M →ₐ[L] Q) (onto : Function.Surjective q₀)
    (kernel : ∀ t,q₀ t=0 ↔ t ∈ TwoSidedIdeal.span
      (W₀.map (tensorTwo (R:=L)) : Set _))
    (graded : ∀ n t, tensorWordIso B₀ t ∈ HomGrade L d n → q₀ t ∈ h n)
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module L (G n)]
    (b : ∀ n, Module.Basis (Letter d n) L (G n))
    (strict : TensorUnaryClosure d h B₀ q₀ graded G b p.step) : False := by
  letI : Module.Free L (h 1) := p.freeDegree 1
  letI : Module.Free L (h 2) := p.freeDegree 2
  letI : Module.Free L (h 3) := p.freeDegree 3
  letI : Module.Finite L (h 1) := p.finiteDegree 1
  letI : Module.Finite L (h 2) := p.finiteDegree 2
  letI : Module.Finite L (h 3) := p.finiteDegree 3
  let rel := relationInWords B₀ W₀
  let hr := relationInWords_length B₀ W₀
  let q := transportTensorQuotient d h B₀ W₀ q₀ onto kernel graded
  let s := scalarInQuotient d h rel q
  let c := descendedConstant d h rel hr q
  have hcs : ∀ r, c (s r)=r := constant_scalar d h rel hr q
  let e := (LinearEquiv.ofBijective s ⟨(show Function.LeftInverse c s from hcs).injective,
    scalar_split_surjective (Classical.choice p.rankZero) s c hcs⟩).symm
  have eScalar (r : L) : (e.symm r).val=algebraMap L Q r := by
    change q.q (algebraMap L (NativeWords L X) r)=_
    exact q.q.commutes r
  let m := p.arityTwo e
  have hone : gradedMul h (e.symm 1) (e.symm 1)=e.symm 1 := by
    apply Subtype.ext
    simp [gradedMul,eScalar]
  have unit : (1:K) ⊗ₜ[L] m.m₀₀ 1 1=(1:K) ⊗ₜ[L] (1:L) := by
    have hh := congrArg
      (TensorProduct.map (LinearMap.id : K →ₗ[L] K) e.toLinearMap)
      (p.residue_bideg 0 0 (e.symm 1) (e.symm 1))
    simpa [m,GlobalData.arityTwo,TensorProduct.map_tmul,hone] using hh
  exact no_rational_tensor_presentation (A:=h 1) (B:=h 2) (C:=h 3) (D:=h 4) (X:=X) (Q:=Q) (M:=M) (dOne p e) (p.step 1) (p.step 2) (p.step 3)
    (p.prefix e) (p.aug_prefix e) h d B₀ W₀ q₀ onto kernel graded G b
    e (LinearEquiv.refl L (h 1)) (LinearEquiv.refl L (h 2)) (LinearEquiv.refl L (h 3))
    p.step strict (fun _ => rfl) m unit
    (by intro a a'; change (1:K) ⊗ₜ[L] p.bideg 1 1 a a' = (1:K) ⊗ₜ[L] gradedMul h a a'; exact p.residue_bideg 1 1 a a')
    (by intro a b'; change (1:K) ⊗ₜ[L] p.bideg 1 2 a b' = (1:K) ⊗ₜ[L] gradedMul h a b'; exact p.residue_bideg 1 2 a b')
    (by intro b' a; change (1:K) ⊗ₜ[L] p.bideg 2 1 b' a = (1:K) ⊗ₜ[L] gradedMul h b' a; exact p.residue_bideg 2 1 b' a)

end P032Taylor.SourceStrict
