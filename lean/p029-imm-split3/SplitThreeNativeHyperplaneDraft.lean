/- UNCOMPILED native hyperplane criterion for the (2,2) action case.
   All fields, every true three-dimensional submodule of 2x2 matrices:
   both realized-line and zero-common-kernel conditions. No finite search
   or encoded matrix surrogate. Dual rank classification/marking quotient,
   full original ring-module bridge still separately needed. -/
import SplitThreeNativeCriterionDraft
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace P029.NativeHyperplanes
open P029.NativeCriterion

variable {k : Type*} [Field k]
abbrev V2 (k : Type*) := Fin 2 → k
abbrev M22 (k : Type*) := Rect k 2

theorem dot_witness (x : V2 k) (hx : x ≠ 0) :
    ∃ y : V2 k, dotProduct x y = 1 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  refine ⟨Pi.single i (x i)⁻¹, ?_⟩
  rw [dotProduct_single,mul_inv_cancel₀ hi']

theorem outer_apply (v w x : V2 k) :
    (Matrix.vecMulVec v w).mulVec x = (dotProduct w x) • v := by
  classical
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

def evalAt (x : V2 k) : M22 k →ₗ[k] V2 k :=
  (Matrix.mulVecBilin k k).flip x

theorem evalAt_surjective (x : V2 k) (hx : x ≠ 0) :
    Function.Surjective (evalAt x) := by
  obtain ⟨w, hw⟩ := dot_witness x hx
  intro v
  refine ⟨Matrix.vecMulVec v w, ?_⟩
  change (Matrix.vecMulVec v w).mulVec x = v
  rw [outer_apply,dotProduct_comm w x,hw,one_smul]

/-- Actual four-dimensional matrix-space rank/nullity. -/
theorem evalAt_ker_dim (x : V2 k) (hx : x ≠ 0) :
    Module.finrank k (evalAt x).ker = 2 := by
  classical
  let f := evalAt x
  have hsur : Function.Surjective f := evalAt_surjective x hx
  have hM : Module.finrank k (M22 k) = 4 := by simp [Module.finrank_matrix]
  have hq : Module.finrank k (M22 k ⧸ f.ker) = 2 := by
    rw [LinearEquiv.finrank_eq f.quotKerEquivRange,
      LinearMap.range_eq_top.mpr hsur]
    simp
  have hh := f.ker.finrank_quotient_add_finrank
  rw [hq,hM] at hh
  change Module.finrank k f.ker = 2
  omega

theorem hyperplane_common_kernel_zero (T : Submodule k (M22 k))
    (hT : Module.finrank k T = 3) :
    CommonKernelZero (T : Set (M22 k)) := by
  classical
  intro x hx
  by_contra hn
  have hle : T ≤ (evalAt x).ker := by
    intro h hh
    exact LinearMap.mem_ker.mpr (hx h hh)
  have hb := Submodule.finrank_mono hle
  rw [hT,evalAt_ker_dim x hn] at hb
  omega

def outer (v : V2 k) : V2 k →ₗ[k] M22 k :=
  vecMulVecBilin k k v

theorem outer_injective (v : V2 k) (hv : v ≠ 0) :
    Function.Injective (outer v) := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  intro a b he
  ext j
  have eq := congrFun (congrFun he i) j
  change v i * a j = v i * b j at eq
  exact mul_left_cancel₀ hi' eq

theorem outer_range_dim (v : V2 k) (hv : v ≠ 0) :
    Module.finrank k (outer v).range = 2 := by
  have he := LinearEquiv.finrank_eq (LinearEquiv.ofInjective (outer v) (outer_injective v hv))
  simpa using he.symm

/-- Every three-dimensional hyperplane has nonzero intersection with each
    of the two-dimensional spaces of maps into a specified nonzero line. -/
theorem hyperplane_line_realized (T : Submodule k (M22 k))
    (hT : Module.finrank k T = 3) (v : V2 k) (hv : v ≠ 0) :
    LineRealized (T : Set (M22 k)) v := by
  classical
  let L := (outer v).range
  have hL : Module.finrank k L = 2 := outer_range_dim v hv
  have hM : Module.finrank k (M22 k) = 4 := by simp [Module.finrank_matrix]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq T L
  have hsup := Submodule.finrank_le (T ⊔ L)
  have hpos : 0 < Module.finrank k (T ⊓ L : Submodule k (M22 k)) := by
    rw [hT,hL] at hdim
    rw [hM] at hsup
    omega
  have hne : ∃ h : M22 k, h ∈ T ⊓ L ∧ h ≠ 0 := by
    by_contra no
    have hz : T ⊓ L = ⊥ := (Submodule.eq_bot_iff _).mpr (fun h hh => by
      by_contra hn
      exact no ⟨h,hh,hn⟩)
    rw [hz, finrank_bot] at hpos
    omega
  obtain ⟨h,hh,hn⟩ := hne
  obtain ⟨ht,hl⟩ := Submodule.mem_inf.mp hh
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hl
  have hwe : Matrix.vecMulVec v w = h := hw
  have hwn : w ≠ 0 := by
    intro hzero
    apply hn
    rw [← hwe,hzero,Matrix.vecMulVec_zero]
  obtain ⟨x,hx⟩ := dot_witness w hwn
  refine ⟨h,ht,⟨x,?_⟩,?_⟩
  · rw [← hwe,outer_apply,hx,one_smul]
  · intro y
    refine ⟨dotProduct w y,?_⟩
    rw [← hwe,outer_apply]

/-- Native criterion at dimension pair (2,2), without any additional
    matrix-space hypotheses beyond dim T = 3. -/
theorem hyperplane_good (T : Submodule k (M22 k))
    (hT : Module.finrank k T = 3) :
    CommonKernelZero (T : Set (M22 k)) ∧
    ∀ v : V2 k, v ≠ 0 → LineRealized (T : Set (M22 k)) v :=
  ⟨hyperplane_common_kernel_zero T hT, fun v hv => hyperplane_line_realized T hT v hv⟩

#print axioms hyperplane_common_kernel_zero
#print axioms hyperplane_line_realized
#print axioms hyperplane_good
end P029.NativeHyperplanes

