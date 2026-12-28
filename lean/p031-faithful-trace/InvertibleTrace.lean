import DedekindNormalization
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
namespace WeaverTrace
open scoped nonZeroDivisors
universe u v w
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
variable (M : Type v) [AddCommGroup M] [Module R M]
theorem conductor_le_trace_of_nonzero_functional (S : Subalgebra R K)
    [IsDedekindDomain S] [IsFractionRing S K]
    (f : M →ₗ[R] S) (m : M) (hm : f m ≠ 0) :
    overringConductor R K S ≤ traceSubmodule R M := by
  classical
  let J : Ideal S := Ideal.span (Set.range f)
  let I : FractionalIdeal S⁰ K := J
  have hJ : J ≠ 0 := by
    intro hz
    have hmem : f m ∈ J := Ideal.subset_span ⟨m,rfl⟩
    rw [hz] at hmem
    exact hm (by simpa using hmem)
  have hI : I ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hJ
  have hinv : I * I⁻¹ = 1 := mul_inv_cancel₀ hI
  intro c hc
  let T : Submodule R K := (traceSubmodule R M).map (Algebra.linearMap R K)
  have hcS (x : S) : ∃ r : R, algebraMap R K r = algebraMap R K c * (x : K) := by
    have hx := ((Submodule.mem_iInf _).mp hc) x
    simp only [Submodule.mem_comap,LinearMap.smulRight_apply,LinearMap.id_apply,Algebra.smul_def] at hx
    exact hx
  have hz' (z : K) (hz : z ∈ I⁻¹) (x : M) :
      ∃ r : R, algebraMap R K r = algebraMap R K c * (f x : K) * z := by
    have hfx : f x ∈ J := Ideal.subset_span ⟨x,rfl⟩
    have hh : (f x : K) * z ∈ I * I⁻¹ :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem S⁰ hfx) hz
    rw [hinv] at hh
    obtain ⟨y,hy⟩ := (FractionalIdeal.mem_one_iff _).mp hh
    obtain ⟨r,hr⟩ := hcS y
    exact ⟨r, by rw [hr, mul_assoc]; change (↑y : K) = (f x : K) * z at hy; rw [hy]⟩
  have base (z : K) (hz : z ∈ I⁻¹) (x : M) :
      algebraMap R K c * (f x : K) * z ∈ T := by
    choose g hg using hz' z hz
    let h : M →ₗ[R] R :=
      { toFun := g
        map_add' := by
          intro x y
          apply IsFractionRing.injective R K
          simp only [hg,map_add,Subalgebra.coe_add]
          ring
        map_smul' := by
          intro r x
          apply IsFractionRing.injective R K
          change algebraMap R K (g (r • x)) = algebraMap R K (r*g x)
          simp only [hg,map_mul,map_smul,Algebra.smul_def,Subalgebra.coe_mul,Subalgebra.coe_algebraMap]
          ring }
    refine ⟨h x, ?_, hg x⟩
    exact (le_iSup (fun f : M →ₗ[R] R => LinearMap.range f) h) ⟨x,rfl⟩
  have onJ (y : S) (hy : y ∈ J) : ∀ z : K, z ∈ I⁻¹ →
      algebraMap R K c * (y : K) * z ∈ T := by
    change y ∈ Submodule.span S (Set.range f) at hy
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x,rfl⟩ := h
      exact fun z hz => base z hz x
    | zero => simp
    | add y y' hy hy' ih ih' =>
      intro z hz
      simpa only [Subalgebra.coe_add,mul_add,add_mul] using T.add_mem (ih z hz) (ih' z hz)
    | smul a y hy ih =>
      intro z hz
      have hh : a • z ∈ I⁻¹ := (↑(I⁻¹ : FractionalIdeal S⁰ K) : Submodule S K).smul_mem a hz
      have ht := ih (a • z) hh
      change algebraMap R K c * (↑y : K) * ((↑a : K) * z) ∈ T at ht
      change algebraMap R K c * (↑a * ↑y : K) * z ∈ T
      convert ht using 1 <;> ring
  have hone : (1 : K) ∈ I * I⁻¹ := by
    rw [hinv]
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨1,map_one _⟩
  have hcT : algebraMap R K c * 1 ∈ T := by
    refine FractionalIdeal.mul_induction_on hone ?_ ?_
    · intro i hi j hj
      obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
      change algebraMap R K c * ((↑y : K) * j) ∈ T
      simpa only [mul_assoc] using onJ y hy j hj
    · intro x y hx hy
      simpa only [mul_add] using T.add_mem hx hy
  rw [mul_one] at hcT
  obtain ⟨r,hr,heq⟩ := hcT
  have hrc : r = c := IsFractionRing.injective R K heq
  simpa [hrc] using hr
#print axioms conductor_le_trace_of_nonzero_functional
end WeaverTrace



