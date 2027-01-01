/-
  The negative conclusion for any competing minimal resolution of the
  indicated local quotient, with only low-degree word data required.
-/
module
public import P032Witness
public import P032Taylor

@[expose] public section
noncomputable section
namespace P032Taylor
open Origin

/-- Here A, B, C may be any finite projective modules in homological
degrees one to three and U, V, W any modules of letters. The augmentation
is the actual quotient by (x²,y²,xyz). No comparison map or projections
are arguments to this theorem. -/
theorem no_rational_presentation {A B C U V W : Type}
    [AddCommGroup A] [Module Local A] [Module.Finite Local A] [Module.Projective Local A]
    [AddCommGroup B] [Module Local B] [Module.Finite Local B] [Module.Projective Local B]
    [AddCommGroup C] [Module Local C] [Module.Finite Local C] [Module.Projective Local C]
    [AddCommGroup U] [Module Local U] [AddCommGroup V] [Module Local V]
    [AddCommGroup W] [Module Local W]
    (s : Beginning Local A B C)
    (aug : ∀ r, quotient r = 0 ↔ ∃ a, s.f a = r) :
    ¬ Nonempty (LowPresentation s U V W) := by
  refine no_low_presentation s local_regular (residue_var 0) (residue_var 1) (residue_var 2) ?_
  intro r
  exact (exact₀ r).symm.trans (aug r)

/-- Non-vacuity with the same ring, augmentation, resolution and letter
modules on both sides of the test. Imposing the degree-three unary
condition alone changes the answer. -/
theorem rational_boundary :
    let s := TestCase.start local_regular (residue_var 0) (residue_var 1) (residue_var 2)
    (∀ r, quotient r = 0 ↔ ∃ a, s.f a = r) ∧
    Nonempty (WordData s (Three Local) (Local × Local) Local) ∧
    ¬ Nonempty (LowPresentation s (Three Local) (Local × Local) Local) := by
  exact ⟨exact₀,⟨TestCase.data local_regular (residue_var 0) (residue_var 1) (residue_var 2)⟩,
    no_rational_presentation (TestCase.start local_regular (residue_var 0)
      (residue_var 1) (residue_var 2)) exact₀⟩

end P032Taylor
