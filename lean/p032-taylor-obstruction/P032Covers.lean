/-
  Minimal projective covers over a local ring. This is used only in
  degrees one, two and three, with no bound on the candidate resolution.
-/
module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R]
variable {A B N : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup N] [Module R N]

/-- In an exact free resolution this is the ordinary minimality of the
incoming differential, expressed without naming the preceding object. -/
def MinimalCover (d : A →ₗ[R] N) : Prop :=
  ∀ a, d a = 0 → a ∈ maximalIdeal R • (⊤ : Submodule R A)

namespace MinimalCover

theorem full [Module.Finite R A] {d : A →ₗ[R] N} (h : MinimalCover d)
    (f : B →ₗ[R] A) (hf : ∀ a, ∃ b, d (f b) = d a) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson
    (I := maximalIdeal R) Module.Finite.fg_top (ringJacobson_eq_maximalIdeal R).symm.le
  intro a _
  obtain ⟨b,hb⟩ := hf a
  exact Submodule.mem_sup.mpr ⟨f b,⟨b,rfl⟩,a - f b,h _ (by rw [map_sub,hb,sub_self]),
    add_sub_cancel _ _⟩

theorem equivalent [Module.Finite R A] [Module.Finite R B]
    [Module.Projective R A] [Module.Projective R B]
    {d : A →ₗ[R] N} {δ : B →ₗ[R] N} (h : MinimalCover d) (h' : MinimalCover δ)
    (image : ∀ n, (∃ a, d a = n) ↔ ∃ b, δ b = n) :
    ∃ e : A ≃ₗ[R] B, ∀ a, δ (e a) = d a := by
  let u := d.codRestrict (LinearMap.range δ) (fun a => (image _).mp ⟨a,rfl⟩)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property δ.rangeRestrict u
    (fun ⟨_,b,hb⟩ => ⟨b,Subtype.ext hb⟩)
  have eq (a : A) : δ (f a) = d a :=
    congrArg Subtype.val (LinearMap.congr_fun hf a)
  have onto : Function.Surjective f := by
    apply h'.full
    intro b
    obtain ⟨a,ha⟩ := (image _).mpr ⟨b,rfl⟩
    exact ⟨a,(eq a).trans ha⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have inv (b : B) : f (g b) = b := LinearMap.congr_fun hg b
  have gonto : Function.Surjective g := by
    apply h.full
    intro a
    exact ⟨f a,by rw [← eq,inv,eq]⟩
  have left (a : A) : g (f a) = a := by
    obtain ⟨b,rfl⟩ := gonto a
    rw [inv]
  exact ⟨LinearEquiv.ofBijective f ⟨Function.LeftInverse.injective left,onto⟩,eq⟩

end MinimalCover

end P032Taylor
