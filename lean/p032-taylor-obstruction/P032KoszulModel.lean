/-
  P032 candidate, UNCOMPILED. Explicit native witness for the BCLP/KPW
  finite-free-DG-resolution sufficient criterion for a Koszul morphism.
  It does not define or claim the general A-infinity strict-presentation
  implication; the independent strict-word bridge consumes this witness.
-/
module
public import P032KoszulGradeAdapters
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul
open Origin CategoryTheory Limits TensorProduct
open scoped ZeroObject

abbrev S := Target

local instance : Nontrivial S :=
  (Ideal.Quotient.nontrivial_iff).mpr equations_proper

local instance : IsLocalHom Origin.quotient := by exact IsLocalHom.of_surjective (R:=R) (S:=S) Origin.quotient Origin.quotient_surjective

local instance : IsLocalRing S :=
  IsLocalRing.of_surjective Origin.quotient Origin.quotient_surjective

theorem source_noetherian : IsNoetherianRing R := inferInstance

theorem target_noetherian : IsNoetherianRing S :=
  isNoetherianRing_of_surjective R S Origin.quotient Origin.quotient_surjective

theorem target_finite : Module.Finite R S := inferInstance

def rationalInSource : ℚ →+* R :=
  (algebraMap Origin.P R).comp MvPolynomial.C

def rationalInTarget : ℚ →+* S := Origin.quotient.comp rationalInSource

theorem rational_in_both :
    Function.Injective rationalInSource ∧ Function.Injective rationalInTarget :=
  ⟨rationalInSource.injective,rationalInTarget.injective⟩

def residueMap : K →+* IsLocalRing.ResidueField S :=
  IsLocalRing.ResidueField.map Origin.quotient

theorem residueMap_surj : Function.Surjective residueMap := by
  intro a
  obtain ⟨s,rfl⟩ := IsLocalRing.residue_surjective a
  obtain ⟨r,rfl⟩ := Origin.quotient_surjective s
  exact ⟨π r,rfl⟩

def actualCommonResidue : K ≃+* IsLocalRing.ResidueField S :=
  RingEquiv.ofBijective residueMap ⟨residueMap.injective,residueMap_surj⟩

theorem degreewise_free (n : ℕ) : Module.Free R (DerivedNative.term n) := by
  match n with
  | 0 => change Module.Free R R; infer_instance
  | 1 => change Module.Free R (Three R); infer_instance
  | 2 => change Module.Free R (Three R); infer_instance
  | 3 => change Module.Free R R; infer_instance
  | n+4 =>
    haveI : Subsingleton (DerivedNative.term (n+4)) :=
      ModuleCat.subsingleton_of_isZero (by
        change IsZero (0 : ModuleCat.{0} R)
        exact isZero_zero _)
    infer_instance

theorem degreewise_finite (n : ℕ) : Module.Finite R (DerivedNative.term n) := by
  match n with
  | 0 => change Module.Finite R R; infer_instance
  | 1 => change Module.Finite R (Three R); infer_instance
  | 2 => change Module.Finite R (Three R); infer_instance
  | 3 => change Module.Finite R R; infer_instance
  | n+4 =>
    haveI : Subsingleton (DerivedNative.term (n+4)) :=
      ModuleCat.subsingleton_of_isZero (by
        change IsZero (0 : ModuleCat.{0} R)
        exact isZero_zero _)
    infer_instance

theorem fibre_augmentation (p : A) :
    actualCommonResidue.symm (IsLocalRing.residue S (TaylorAlg.rationalAug p)) =
      H.aug (fibreAlgEquiv ((1:K) ⊗ₜ[R] p)) := by
  change actualCommonResidue.symm (IsLocalRing.residue S (Origin.quotient p.coords.zero)) =
    H.aug (fibreAlgHom ((1:K) ⊗ₜ[R] p))
  rw [fibreAlgHom_eq_linear,bcLinear_tmul]
  simp only [one_smul]
  change actualCommonResidue.symm (IsLocalRing.residue S (Origin.quotient p.coords.zero)) =
    π p.coords.zero
  apply actualCommonResidue.injective
  rw [actualCommonResidue.apply_symm_apply]
  rfl

def wProjLinear (w : ℕ) : H K →ₗ[K] H K where
  toFun := wProj K w
  map_add' a b := by ext i <;> simp [wProj] <;> split <;> simp_all
  map_smul' r a := by ext i <;> simp [wProj] <;> split <;> simp_all

def hProjLinear (d : ℕ) : H K →ₗ[K] H K where
  toFun := hProj K d
  map_add' a b := by ext i <;> simp [hProj] <;> split <;> simp_all
  map_smul' r a := by ext i <;> simp [hProj] <;> split <;> simp_all

theorem weight_fixed (w : ℕ) (h : H K) :
    wProj K w h=h ↔ H.homogeneous w h := by
  constructor
  · intro e
    refine ⟨?_,?_,?_⟩
    · intro hn
      have q := congrArg H.scalar e
      simpa [wProj,hn] using q.symm
    · intro hn
      funext i
      have q := congrArg (fun x : H K => x.letters i) e
      simpa [wProj,hn] using q.symm
    · intro hn
      have q := congrArg H.top e
      simpa [wProj,hn] using q.symm
  · rintro ⟨h0,h1,h2⟩
    ext i
    · by_cases hn : w=0 <;> simp [wProj,hn,h0]
    · by_cases hn : w=1 <;> simp [wProj,hn,h1]
    · by_cases hn : w=2 <;> simp [wProj,hn,h2]

theorem hom_fixed (d : ℕ) (h : H K) :
    hProj K d h=h ↔ homPart d h := by
  constructor
  · intro e
    refine ⟨?_,?_,?_⟩
    · intro hn
      have q := congrArg H.scalar e
      simpa [hProj,hn] using q.symm
    · intro i hn
      have q := congrArg (fun x : H K => x.letters i) e
      simpa [hProj,hn] using q.symm
    · intro hn
      have q := congrArg H.top e
      simpa [hProj,hn] using q.symm
  · rintro ⟨h0,h1,h2⟩
    ext i
    · by_cases hn : d=0 <;> simp [hProj,hn,h0]
    · by_cases hn : d=letterDegree i <;> simp [hProj,hn,h1]
    · by_cases hn : d=2 <;> simp [hProj,hn,h2]

/-- The weight and internal projections are actual orthogonal decompositions
    of the residue algebra. -/
theorem weight_sum (h : H K) : (∑ w : Fin 3, wProj K w.val h)=h := by
  ext i <;> simp [Fin.sum_univ_succ,wProj]

theorem hom_sum (h : H K) : (∑ d : Fin 4, hProj K d.val h)=h := by
  ext i
  · simp [Fin.sum_univ_succ,hProj]
  · fin_cases i <;> simp [Fin.sum_univ_succ,hProj,letterDegree]
  · simp [Fin.sum_univ_succ,hProj]

theorem weight_orthogonal (w t : ℕ) (h : H K) :
    wProj K w (wProj K t h)=if w=t then wProj K w h else 0 := by
  by_cases e : w=t
  · subst t
    ext i <;> simp only [if_pos rfl,wProj] <;> split <;> simp_all
  · ext i <;> simp only [if_neg e,wProj,H.zero_scalar,H.zero_letters,H.zero_top] <;>
      split <;> (try split) <;> simp_all

theorem hom_orthogonal (w t : ℕ) (h : H K) :
    hProj K w (hProj K t h)=if w=t then hProj K w h else 0 := by
  by_cases e : w=t
  · subst t
    ext i <;> simp only [if_pos rfl,hProj] <;> split <;> simp_all
  · ext i <;> simp only [if_neg e,hProj,H.zero_scalar,H.zero_letters,H.zero_top] <;>
      split <;> (try split) <;> simp_all

/-- A specialized, executable certificate type. It records the actual native
    model and actual algebra/module/graded properties needed for BCLP 2.1,
    2.4, 2.6 and Remark 2.7. No supplied predicate called Koszul occurs. -/
structure ExplicitKoszulDGModel : Prop where
  surjective : Function.Surjective Origin.quotient
  finite : Module.Finite R S
  sourceNoetherian : IsNoetherianRing R
  targetNoetherian : IsNoetherianRing S
  containsRationals : Function.Injective rationalInSource ∧ Function.Injective rationalInTarget
  freeModules : ∀ n, Module.Free R (DerivedNative.term n)
  finiteModules : ∀ n, Module.Finite R (DerivedNative.term n)
  nativeResolution : QuasiIso DerivedNative.aug
  degreewiseGrade : ∀ n (v : DerivedNative.term n),
    (termGradeEquiv n v).val=insertDegree n v
  d2 : ∀ p : A, TaylorAlg.differential (Xloc 2) (TaylorAlg.differential (Xloc 2) p)=0
  leibniz : ∀ p q : A, TaylorAlg.differential (Xloc 2) (p*q)=
    TaylorAlg.differential (Xloc 2) p*q+TaylorAlg.sign p*TaylorAlg.differential (Xloc 2) q
  degreeProduct : ∀ m n (p q : A), TaylorAlg.degree m p → TaylorAlg.degree n q →
    TaylorAlg.degree (m+n) (p*q)
  degreeDiff : ∀ n (p : A), TaylorAlg.degree (n+1) p →
    TaylorAlg.degree n (TaylorAlg.differential (Xloc 2) p)
  degreeSign : ∀ n (p : A), TaylorAlg.degree n p →
    TaylorAlg.sign p=((-1:R)^n)•p
  degreeZeroDiff : ∀ p : A, TaylorAlg.degree 0 p →
    TaylorAlg.differential (Xloc 2) p=0
  degreeComplex : ∀ n (v : DerivedNative.term (n+1)),
    TaylorAlg.differential (Xloc 2) (insertDegree (n+1) v)=
      insertDegree n (DerivedNative.step n v)
  totalDecomposition : ∀ p : A, p=insertDegree 0 p.coords.zero+
    insertDegree 1 p.coords.one+insertDegree 2 p.coords.two+insertDegree 3 p.coords.three
  algebraAugmentation : ∀ p : A, rationalAugAlg p=TaylorAlg.rationalAug p
  augmentationPositive : ∀ n (p : A), n≠0 → TaylorAlg.degree n p → rationalAugAlg p=0
  augmentationChain : ∀ p : A, TaylorAlg.rationalAug (TaylorAlg.differential (Xloc 2) p)=0
  actualTorModel : ∀ n, Nonempty
    (((DerivedNative.baseChange.leftDerived n).obj (ModuleCat.of R S)) ≅ DerivedNative.fibre.X n)
  fibreAlgebra : ∀ t : K ⊗[R] A, fibreAlgEquiv t=bcLinear t
  fibreOriginalDegree : ∀ n (a : K) (v : DerivedNative.term n),
    homPart n (fibreAlgEquiv (a ⊗ₜ[R] insertDegree n v))
  fibreDifferential : (TaylorAlg.differential (x:=Xloc 0) (y:=Xloc 1) (Xloc 2)).baseChange K=0
  fibreAugmentation : ∀ p : A, actualCommonResidue.symm
    (IsLocalRing.residue S (TaylorAlg.rationalAug p))=
      H.aug (fibreAlgEquiv ((1 : K) ⊗ₜ[R] p))
  weightDecomp : ∀ h : H K, (∑ w : Fin 3, wProj K w.val h)=h
  homDecomp : ∀ h : H K, (∑ d : Fin 4, hProj K d.val h)=h
  weightProjection : ∀ w (h : H K), wProjLinear w h=h ↔ H.homogeneous w h
  homProjection : ∀ d (h : H K), hProjLinear d h=h ↔ homPart d h
  weightOrthogonal : ∀ w t (h : H K), wProj K w (wProj K t h)=
    if w=t then wProj K w h else 0
  homOrthogonal : ∀ w t (h : H K), hProj K w (hProj K t h)=
    if w=t then hProj K w h else 0
  commuteGrades : ∀ d w (h : H K),
    hProj K d (wProj K w h)=wProj K w (hProj K d h)
  weightProducts : ∀ m n (a b : H K), H.homogeneous m a → H.homogeneous n b →
    H.homogeneous (m+n) (a*b)
  homProducts : ∀ m n (a b : H K), homPart m a → homPart n b →
    homPart (m+n) (a*b)
  weightZero : ∀ h : H K, H.homogeneous 0 h ↔ h=H.wt0 h.scalar
  residueAugmentation : ∀ h : H K, residueAugAlg h=H.aug h
  residueAugmentationBidegree : ∀ w d (h : H K), H.homogeneous w h →
    homPart d h → (w≠0 ∨ d≠0) → residueAugAlg h=0
  FgradeDecomposition : ∀ n (v : F K n),
    (∑ w : Fin (n+3), ∑ d : Fin (3*n+4), fBiproj K n w.val d.val v)=v
  FgradeFixed : ∀ n w d (v : F K n),
    fBiproj K n w d v=v ↔ weightPart K n w v ∧ internalF K n d v
  FgradeOrthogonal : ∀ n w d W D (v : F K n),
    fBiproj K n w d (fBiproj K n W D v)=if w=W ∧ d=D then fBiproj K n w d v else 0
  resolutionAugmentationBidegree : ∀ w d (v : F K 0),
    weightPart K 0 w v → internalF K 0 d v → (w≠0 ∨ d≠0) → augmentation K v=0
  augmentSurj : Function.Surjective (augmentation K)
  augmentedExact : Function.Exact (boundary K 0) (augmentation K)
  exactAll : ∀ n, Function.Exact (boundary K (n+1)) (boundary K n)
  weightLinear : ∀ n w v, weightPart K (n+1) w v → weightPart K n w (boundary K n v)
  internalLinear : ∀ n d v, internalF K (n+1) d v → internalF K n d (boundary K n v)
  internalAction : ∀ n d e (h : H K) (v : F K n),
    homPart d h → internalF K n e v → internalF K n (d+e) (h•v)
  weightAction : ∀ n m w (h : H K) (v : F K n),
    H.homogeneous m h → weightPart K n w v → weightPart K n (m+w) (h•v)
  basisLinear : ∀ n j, weightPart K n n (gradedFreeBasis K n j) ∧
    internalF K n j.1.val (gradedFreeBasis K n j)
  minimal : ∀ n v, boundary K n v ∈ Submodule.span (H K)
    {u : F K n | ∃ h : H K, h.scalar=0 ∧ ∃ w : F K n, u=h•w}
  dgExact : ∀ n, Function.Exact (dgBoundary K (n+1)) (dgBoundary K n)
  dgAugExact : Function.Exact (dgBoundary K 0) (augmentation K)
  dgWeight : ∀ n w v, weightPart K (n+1) w v → weightPart K n w (dgBoundary K n v)
  dgInternal : ∀ n d v, internalF K (n+1) d v → internalF K n d (dgBoundary K n v)
  dgMinimal : ∀ n v, dgBoundary K n v ∈ Submodule.span (H K)
    {u : F K n | ∃ h : H K, h.scalar=0 ∧ ∃ w : F K n, u=h•w}
  dgSigned : ∀ n d e (h : H K) (v : F K (n+1)),
    homPart d h → internalF K (n+1) e v →
    dgBoundary K n (h•v)=signCoefficient K d • (h•dgBoundary K n v)

theorem actual_koszul_model : ExplicitKoszulDGModel where
  surjective := Origin.quotient_surjective
  finite := target_finite
  sourceNoetherian := source_noetherian
  targetNoetherian := target_noetherian
  containsRationals := rational_in_both
  freeModules := degreewise_free
  finiteModules := degreewise_finite
  nativeResolution := DerivedNative.aug_quasiIso
  degreewiseGrade := termGradeEquiv_value
  d2 := TaylorAlg.differential_square
  leibniz := TaylorAlg.graded_leibniz
  degreeProduct := fun _ _ _ _ => TaylorAlg.degree_product
  degreeDiff := fun _ _ => TaylorAlg.differential_degree
  degreeSign := fun _ _ => TaylorAlg.homogeneous_sign
  degreeZeroDiff := fun _ => TaylorAlg.differential_zero_degree_zero
  degreeComplex := insert_d
  totalDecomposition := all_components
  algebraAugmentation := fun _ => rfl
  augmentationPositive := fun _ _ => rationalAugAlg_positive
  augmentationChain := TaylorAlg.rationalAug_d_zero
  actualTorModel := fun n => ⟨DerivedNative.actualTor n⟩
  fibreAlgebra := fibreAlgHom_eq_linear
  fibreOriginalDegree := fibre_insert_homogeneous
  fibreDifferential := fibre_total_d_zero
  fibreAugmentation := fibre_augmentation
  weightDecomp := weight_sum
  homDecomp := hom_sum
  weightProjection := weight_fixed
  homProjection := hom_fixed
  weightOrthogonal := weight_orthogonal
  homOrthogonal := hom_orthogonal
  commuteGrades := grade_projections_commute K
  weightProducts := fun _ _ _ _ => H.homogeneous_mul
  homProducts := fun _ _ _ _ => homPart_mul K
  weightZero := H.weight0_iff
  residueAugmentation := fun _ => rfl
  residueAugmentationBidegree := fun _ _ _ => residueAug_bidegree
  FgradeDecomposition := fBiproj_sum K
  FgradeFixed := fBiproj_fixed K
  FgradeOrthogonal := fBiproj_orthogonal K
  resolutionAugmentationBidegree := fun _ _ _ => resolutionAug_bidegree K
  augmentSurj := augmentation_surjective K
  augmentedExact := augmentation_exact K
  exactAll := boundary_exact K
  weightLinear := boundary_preserves_weight K
  internalLinear := boundary_internal K
  internalAction := fun _ _ _ _ _ => internal_action K
  weightAction := fun _ _ _ _ _ => weight_action K
  basisLinear := gradedFreeBasis_homogeneous K
  minimal := boundary_minimal K
  dgExact := dgBoundary_exact K
  dgAugExact := dgBoundary_aug_exact K
  dgWeight := dgBoundary_weight K
  dgInternal := dgBoundary_internal K
  dgMinimal := dgBoundary_minimal K
  dgSigned := fun _ _ _ _ _ => dgBoundary_signed K

end P032Taylor.FibreKoszul
