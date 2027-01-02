/-
UNCOMPILED original-facing P032 terminal, source-facing actual quotient.
KPW Q5.3.9: surjective Koszul local homomorphism in characteristic zero
failing every strict presentation. This statement excludes even the
weaker global m₁/m₂-relevant presentation. No finite projected data is
provided as a hypothesis. No full A-infinity library is asserted.
-/
module
public import P032OriginalUnaryRestriction
public import P032OriginalSourceKoszul

@[expose] public section
noncomputable section
namespace P032Taylor
open Origin IsLocalRing SourceStrict FibreKoszul.SourceFacing
open scoped TensorProduct

theorem original_rational_Koszul_and_no_globalStrict :
    BCLPSourceKoszul ∧
    (∀ (Q X M : Type) [Ring Q] [Algebra SourceStrict.L Q]
      [AddCommGroup M] [Module SourceStrict.L M]
      (h : ℕ → Submodule SourceStrict.L Q) [GradedAlgebra h]
      (p : SourceStrict.GlobalData h)
      (d : X → ℕ) (B₀ : Module.Basis X SourceStrict.L M)
      (W₀ : Submodule SourceStrict.L (M ⊗[SourceStrict.L] M))
      (q₀ : TensorAlgebra SourceStrict.L M →ₐ[SourceStrict.L] Q)
      (onto : Function.Surjective q₀)
      (kernel : ∀ t,q₀ t=0 ↔ t ∈ TwoSidedIdeal.span
        (W₀.map (tensorTwo (R:=SourceStrict.L)) : Set _))
      (graded : ∀ n t, tensorWordIso B₀ t ∈ HomGrade SourceStrict.L d n → q₀ t ∈ h n)
      (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module SourceStrict.L (G n)]
      (b : ∀ n, Module.Basis (Letter d n) SourceStrict.L (G n))
      (source : SourceStrict.GlobalUnarySource h p d B₀ q₀), False) := by
  refine ⟨actual_BCLPSourceKoszul,?_⟩
  intro Q X M _ _ _ _ h _ p d B₀ W₀ q₀ onto kernel graded G _ _ b source
  exact SourceStrict.no_original_global_strict_presentation h p d B₀ q₀ W₀ onto kernel graded G b source

end P032Taylor
