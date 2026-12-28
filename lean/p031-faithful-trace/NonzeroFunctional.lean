import InvertibleTrace
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Dual.Lemmas
namespace WeaverTrace
open scoped nonZeroDivisors
universe u v
variable (R : Type u) [CommRing R] [IsDomain R]
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.IsTorsionFree R M] [Nontrivial M]
theorem exists_nonzero_functional : ∃ (f : M →ₗ[R] R) (x : M), f x ≠ 0 := by
  classical
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  let e := LocalizedModule.mkLinearMap R⁰ M
  have he : e x ≠ 0 := by
    intro h0
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff R⁰ e).mp h0
    exact hx ((smul_eq_zero.mp hs).resolve_left (nonZeroDivisors.ne_zero s.prop))
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one (FractionRing R) he
  let g' : M →ₗ[R] FractionRing R := (g.restrictScalars R).comp e
  have hg' : g' x = 1 := hg
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ (fun i => g' (s i))
  have hAll (y : M) : IsLocalization.IsInteger R ((b : R) • g' y) := by
    have hy : y ∈ Submodule.span R (Set.range s) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact hb i
    | zero => exact ⟨0, by simp⟩
    | add a a' ha ha' ih ih' =>
      simpa only [map_add,smul_add] using IsLocalization.isInteger_add ih ih'
    | smul a y hy ih =>
      simpa only [map_smul,smul_comm (b : R) a] using IsLocalization.isInteger_smul (a := a) ih
  choose k hk using hAll
  let f : M →ₗ[R] R :=
    { toFun := k
      map_add' := by
        intro a a'
        apply IsFractionRing.injective R (FractionRing R)
        simp only [hk,map_add,smul_add]
      map_smul' := by
        intro a y
        apply IsFractionRing.injective R (FractionRing R)
        simp only [RingHom.id_apply,hk,map_smul,smul_eq_mul,Algebra.smul_def,map_mul]
        ring }
  refine ⟨f,x,?_⟩
  intro hz
  have hh := hk x
  change k x = 0 at hz
  rw [hz,map_zero,hg',Algebra.smul_def,mul_one] at hh
  exact nonZeroDivisors.ne_zero b.prop ((IsFractionRing.injective R (FractionRing R)) (by simpa using hh.symm))
#print axioms exists_nonzero_functional
end WeaverTrace


