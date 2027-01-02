/-
Specialize the strict-presentation projection to the exact rational local
quotient already proved in P032Rational to admit no low presentation.
The premise is the full homogeneous quadratic quotient data, not
LowPresentation. This does not need to reprove any prior Taylor facts.
-/
module
public import P032StrictTerminal
public import P032Rational
public import P032TensorTransport
public import P032ArityProjection

@[expose] public section
noncomputable section
namespace P032Taylor
open Origin
open IsLocalRing
open scoped TensorProduct

variable {X Q A B C : Type} [Ring Q] [Algebra Local Q]
  [AddCommGroup A] [Module Local A] [Module.Finite Local A] [Module.Projective Local A]
  [AddCommGroup B] [Module Local B] [Module.Finite Local B] [Module.Projective Local B]
  [AddCommGroup C] [Module Local C] [Module.Finite Local C] [Module.Projective Local C]

theorem no_rational_strict_presentation
    (s : Beginning Local A B C)
    (aug : ∀ r, quotient r=0 ↔ ∃ a, s.f a=r)
    (h : ℕ → Submodule Local Q) [GradedAlgebra h]
    (d : X → ℕ)
    (rel : Submodule Local (NativeWords Local X)) (hr : rel ≤ lengthGrade Local X 2)
    (q : GradedQuotient (homGradeFamily Local d) h
      (TwoSidedIdeal.span (rel : Set (NativeWords Local X))))
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module Local (G n)]
    (b : ∀ n, Module.Basis (Letter d n) Local (G n))
    (e₀ : h 0 ≃ₗ[Local] Local) (e₁ : h 1 ≃ₗ[Local] A)
    (e₂ : h 2 ≃ₗ[Local] B) (e₃ : h 3 ≃ₗ[Local] C)
    (δ : ∀ n, h (n+1) →ₗ[Local] h n)
    (strict : GlobalUnaryClosure d h q G b δ)
    (hdiff : ∀ c : C, e₂ (δ 2 (e₃.symm c))=s.h c)
    (m : BinaryFragment s) (compat : BinaryFibre h m e₁ e₂ e₃) : False := by
  exact no_rational_presentation s aug
    ⟨strict_projection h d rel hr q G b e₀ e₁ e₂ e₃ δ strict hdiff m compat⟩


/-- The same conclusion for the literal native TensorAlgebra, before
transport to the monoid-algebra word representation. The degree-wise
module isomorphisms and binary fibre identities come from the actual
minimal A-infinity resolution presentation. -/
theorem no_rational_tensor_presentation
    {M : Type} [AddCommGroup M] [Module Local M]
    {D : Type} [AddCommGroup D] [Module Local D]
    (d₁ : A →ₗ[Local] Local) (d₂ : B →ₗ[Local] A)
    (d₃ : C →ₗ[Local] B) (d₄ : D →ₗ[Local] C)
    (pre : MinimalPrefix d₁ d₂ d₃ d₄)
    (aug : ∀ r, quotient r=0 ↔ ∃ a, d₁ a=r)
    (h : ℕ → Submodule Local Q) [GradedAlgebra h]
    (d : X → ℕ) (B₀ : Module.Basis X Local M)
    (W₀ : Submodule Local (M ⊗[Local] M))
    (q₀ : TensorAlgebra Local M →ₐ[Local] Q)
    (onto : Function.Surjective q₀)
    (kernel : ∀ t,q₀ t=0 ↔ t ∈ TwoSidedIdeal.span
      (W₀.map (tensorTwo (R:=Local)) : Set _))
    (graded : ∀ n t, tensorWordIso B₀ t ∈ HomGrade Local d n → q₀ t ∈ h n)
    (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module Local (G n)]
    (b : ∀ n, Module.Basis (Letter d n) Local (G n))
    (e₀ : h 0 ≃ₗ[Local] Local) (e₁ : h 1 ≃ₗ[Local] A)
    (e₂ : h 2 ≃ₗ[Local] B) (e₃ : h 3 ≃ₗ[Local] C)
    (δ : ∀ n, h (n+1) →ₗ[Local] h n)
    (strict : TensorUnaryClosure d h B₀ q₀ graded G b δ)
    (hdiff : ∀ c : C, e₂ (δ 2 (e₃.symm c))=d₃ c)
    (m : ArityTwoData pre.beginning)
    (unit : (1 : ResidueField Local) ⊗ₜ[Local] m.m₀₀ 1 1 =
      (1 : ResidueField Local) ⊗ₜ[Local] (1:Local))
    (pair : ∀ a a' : A, (1 : ResidueField Local) ⊗ₜ[Local] m.m₁₁ a a' =
      (1 : ResidueField Local) ⊗ₜ[Local] e₂ (gradedMul h (e₁.symm a) (e₁.symm a')))
    (mix : ∀ a : A, ∀ b : B, (1 : ResidueField Local) ⊗ₜ[Local] m.m₁₂ a b =
      (1 : ResidueField Local) ⊗ₜ[Local] e₃ (gradedMul h (e₁.symm a) (e₂.symm b)))
    (rev : ∀ b : B, ∀ a : A, (1 : ResidueField Local) ⊗ₜ[Local] m.m₂₁ b a =
      (1 : ResidueField Local) ⊗ₜ[Local] e₃ (gradedMul h (e₂.symm b) (e₁.symm a))) : False :=
  no_rational_strict_presentation pre.beginning aug h d (relationInWords B₀ W₀)
    (relationInWords_length B₀ W₀)
    (transportTensorQuotient d h B₀ W₀ q₀ onto kernel graded)
    G b e₀ e₁ e₂ e₃ δ
    (tensor_unary_transport d h B₀ W₀ q₀ onto kernel graded G b δ strict) hdiff
    m.fragment (m.fibre h e₁ e₂ e₃ unit pair mix rev)

end P032Taylor
