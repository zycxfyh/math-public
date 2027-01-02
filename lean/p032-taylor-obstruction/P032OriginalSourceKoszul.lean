/-
UNCOMPILED candidate, source-facing P032 positive bridge.
BCLP Definitions 2.1, 2.4, 2.6 and Remark 2.7; KPW Definition 5.1.1.
The actual DG resolution, zero-differential derived fibre, and existence
of a weight grading and linear minimal free resolution are separate
witness predicates. This is a specialization at the actual Origin
quotient, not a generic model-category or DGA-independence theorem.
-/
module
public import P032KoszulModel

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul.SourceFacing
open Origin CategoryTheory TensorProduct

local instance : Nontrivial Target :=
  (Ideal.Quotient.nontrivial_iff).mpr equations_proper
local instance : IsLocalHom Origin.quotient :=
  IsLocalHom.of_surjective (R:=R) (S:=S) Origin.quotient Origin.quotient_surjective
local instance : IsLocalRing Target :=
  IsLocalRing.of_surjective Origin.quotient Origin.quotient_surjective

/-- A finite surjective local homomorphism between Noetherian local rings
containing the rationals, with the common residue field. -/
structure SourceLocalMap : Prop where
  sourceNoetherian : IsNoetherianRing R
  targetNoetherian : IsNoetherianRing S
  localHom : IsLocalHom Origin.quotient
  surjective : Function.Surjective Origin.quotient
  finite : Module.Finite R S
  sourceRational : Function.Injective rationalInSource
  targetRational : Function.Injective rationalInTarget
  commonResidue : Nonempty (K ≃+* IsLocalRing.ResidueField S)

/-- One actual degreewise free nonnegative DG-algebra resolution of the
target. The underlying Mathlib complex and augmentation agree with the
native algebra differential and algebra augmentation. -/
structure DGAResolutionWitness : Prop where
  free : ∀ n, Module.Free R (DerivedNative.term n)
  finite : ∀ n, Module.Finite R (DerivedNative.term n)
  quasiIso : QuasiIso DerivedNative.aug
  grade : ∀ n (v : DerivedNative.term n),
    (termGradeEquiv n v).val=insertDegree n v
  exhaustive : ∀ p : A, p=insertDegree 0 p.coords.zero+
    insertDegree 1 p.coords.one+insertDegree 2 p.coords.two+insertDegree 3 p.coords.three
  square : ∀ p : A, TaylorAlg.differential (Xloc 2) (TaylorAlg.differential (Xloc 2) p)=0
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
  differentialUnderlying : ∀ n (v : DerivedNative.term (n+1)),
    TaylorAlg.differential (Xloc 2) (insertDegree (n+1) v)=
      insertDegree n (DerivedNative.step n v)
  degreeZeroAugUnderlying : ∀ r : R,
    rationalAugAlg (insertDegree 0 r)=DerivedNative.augMor r
  augmentationPositive : ∀ n (p : A), n≠0 → TaylorAlg.degree n p → rationalAugAlg p=0
  augmentationChain : ∀ p : A, rationalAugAlg (TaylorAlg.differential (Xloc 2) p)=0

/-- The derived fibre of this actual model is a zero-differential
augmented graded algebra, so formality follows by the identity
zero-differential model. The native Tor objects compute its graded terms.
There is no supplied assertion called `formal` to be accepted without proof. -/
structure ZeroDerivedFibreWitness : Prop where
  tor : ∀ n, Nonempty
    (((DerivedNative.baseChange.leftDerived n).obj (ModuleCat.of R S)) ≅ DerivedNative.fibre.X n)
  differentialZero :
    (TaylorAlg.differential (x:=Xloc 0) (y:=Xloc 1) (Xloc 2)).baseChange K=0
  algebraIso : ∃ e : K ⊗[R] A ≃ₐ[K] H K,
    (∀ n (a : K) (v : DerivedNative.term n),
      homPart n (e (a ⊗ₜ[R] insertDegree n v))) ∧
    (∀ p : A, actualCommonResidue.symm (IsLocalRing.residue S (rationalAugAlg p))=
      residueAugAlg (e ((1:K) ⊗ₜ[R] p)))
  homDecomp : ∀ h : H K, (∑ d : Fin 4, hProj K d.val h)=h
  homProjection : ∀ d (h : H K), hProjLinear d h=h ↔ homPart d h
  homOrthogonal : ∀ d e (h : H K), hProj K d (hProj K e h)=
    if d=e then hProj K d h else 0
  homProducts : ∀ m n (a b : H K), homPart m a → homPart n b →
    homPart (m+n) (a*b)

/-- Existence of the weight grading in BCLP 2.1 is expressed by genuine
linear projections. Finite exhaustive decomposition and orthogonality
express the direct sum; grade multiplication and grade-zero scalars
express the algebra grading. These projections are quantified, not
fixed to the concrete construction. -/
structure WeightGrading (P : ℕ → H K →ₗ[K] H K) : Prop where
  sum : ∀ h : H K, (∑ w : Fin 3, P w.val h)=h
  orthogonal : ∀ w t (h : H K), P w (P t h)=if w=t then P w h else 0
  mul : ∀ m n (a b : H K), P m a=a → P n b=b → P (m+n) (a*b)=a*b
  scalarZero : ∀ h : H K, P 0 h=h ↔ h=H.wt0 h.scalar
  commutesHom : ∀ d w (h : H K), hProj K d (P w h)=P w (hProj K d h)

/-- A genuinely linearly generated minimal graded free resolution, whose
terms carry a simultaneous internal/weight direct sum. The native
`gradedFreeBasis` is a Module.Basis of each actual F K n; its degrees are
checked against the quantified projections. Boundary and augmentation
are actual H K-linear maps, with exactness over every n. -/
structure LinearMinimalResolution
    (P : ℕ → H K →ₗ[K] H K)
    (J : ∀ n w d : ℕ, F K n →ₗ[K] F K n) : Prop where
  sum : ∀ n (v : F K n),
    (∑ w : Fin (n+3), ∑ d : Fin (3*n+4), J n w.val d.val v)=v
  orthogonal : ∀ n w d W D (v : F K n),
    J n w d (J n W D v)=if w=W ∧ d=D then J n w d v else 0
  augmentSurj : Function.Surjective (augmentation K)
  augmentExact : Function.Exact (boundary K 0) (augmentation K)
  exactAll : ∀ n, Function.Exact (boundary K (n+1)) (boundary K n)
  homogeneousDiff : ∀ n w d (v : F K (n+1)), J (n+1) w d v=v →
    J n w d (boundary K n v)=boundary K n v
  homogeneousAction : ∀ n m i w d (a : H K) (v : F K n),
    P m a=a → homPart i a → J n w d v=v →
    J n (m+w) (i+d) (a•v)=a•v
  augmentationGrade : ∀ w d (v : F K 0),
    J 0 w d v=v → (w≠0 ∨ d≠0) → augmentation K v=0
  linearGenerators : ∀ n j,
    J n n j.1.val (gradedFreeBasis K n j)=gradedFreeBasis K n j
  minimal : ∀ n v, boundary K n v ∈ Submodule.span (H K)
    {u : F K n | ∃ a : H K, residueAugAlg a=0 ∧ ∃ v : F K n, u=a•v}

/-- BCLP 2.1, 2.4 and 2.6 specialized to the actual map; the witness
objects are the concrete native resolution and its derived fibre, and
the independent weight/linear-resolution predicates quantify the
alternative grading. This is a sufficient witness for Koszulness,
not a generic equivalence on arbitrary morphisms. -/
def BCLPSourceKoszul : Prop :=
  SourceLocalMap ∧ DGAResolutionWitness ∧ ZeroDerivedFibreWitness ∧
    ∃ (P : ℕ → H K →ₗ[K] H K) (J : ∀ n w d : ℕ, F K n →ₗ[K] F K n),
      WeightGrading P ∧ LinearMinimalResolution P J

theorem actual_BCLPSourceKoszul : BCLPSourceKoszul := by
  let E := actual_koszul_model
  refine ⟨?_,?_,?_,wProjLinear,fBiproj K,?_,?_⟩
  · exact ⟨E.sourceNoetherian,E.targetNoetherian,inferInstance,E.surjective,E.finite,
      E.containsRationals.1,E.containsRationals.2,⟨actualCommonResidue⟩⟩
  · refine ⟨E.freeModules,E.finiteModules,E.nativeResolution,E.degreewiseGrade,
      E.totalDecomposition,E.d2,E.leibniz,E.degreeProduct,E.degreeDiff,E.degreeSign,
      E.degreeZeroDiff,E.degreeComplex,?_,E.augmentationPositive,?_⟩
    · intro r
      rfl
    · exact E.augmentationChain
  · refine ⟨E.actualTorModel,E.fibreDifferential,?_,E.homDecomp,E.homProjection,
      E.homOrthogonal,E.homProducts⟩
    refine ⟨fibreAlgEquiv,E.fibreOriginalDegree,?_⟩
    intro p
    exact E.fibreAugmentation p
  · refine ⟨E.weightDecomp,E.weightOrthogonal,?_,?_,E.commuteGrades⟩
    · intro m n a b ha hb
      exact (E.weightProjection _ _).mpr (E.weightProducts _ _ _ _
        ((E.weightProjection _ _).mp ha) ((E.weightProjection _ _).mp hb))
    · intro h
      exact (E.weightProjection 0 h).trans (E.weightZero h)
  · refine ⟨E.FgradeDecomposition,E.FgradeOrthogonal,E.augmentSurj,E.augmentedExact,
      E.exactAll,?_,?_,?_,?_,?_⟩
    · intro n w d v hv
      obtain ⟨hw,hd⟩ := (E.FgradeFixed _ _ _ _).mp hv
      exact (E.FgradeFixed _ _ _ _).mpr
        ⟨E.weightLinear _ _ _ hw,E.internalLinear _ _ _ hd⟩
    · intro n m i w d a v ha hi hv
      obtain ⟨hw,hd⟩ := (E.FgradeFixed _ _ _ _).mp hv
      exact (E.FgradeFixed _ _ _ _).mpr
        ⟨E.weightAction _ _ _ _ _ ((E.weightProjection _ _).mp ha) hw,
          E.internalAction _ _ _ _ _ hi hd⟩
    · intro w d v hv h
      obtain ⟨hw,hd⟩ := (E.FgradeFixed _ _ _ _).mp hv
      exact E.resolutionAugmentationBidegree _ _ _ hw hd h
    · intro n j
      exact (E.FgradeFixed _ _ _ _).mpr (E.basisLinear n j)
    · intro n v
      simpa [residueAugAlg,H.aug] using E.minimal n v

end P032Taylor.FibreKoszul.SourceFacing
