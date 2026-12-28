/- Uncompiled structural normal-form proof candidate for P029.
   Original field arbitrary, top dimension 3, radical dimension 2.
   This proves coordinate-normalization once the actual three spanning maps
   have the stated rank-one/shared-functional form, via native invertible
   right multiplication. The separate rank-one-map span/independence
   decomposition, module bridge, fixed-ring stabilizer cardinality remain.
   No bit encoding or finite graph oracle in this module. -/
import SplitThreeNativeCriterionDraft
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace P029.NativeNormalForms
open P029.NativeCriterion

variable {k : Type*} [Field k]

abbrev M23 (k : Type*) := Rect k 3
abbrev M33 (k : Type*) := Matrix (Fin 3) (Fin 3) k

def rows3 (a b c : Fin 3 → k) : M33 k :=
  Matrix.of (fun i j => if i = 0 then a j else if i = 1 then b j else c j)

def firstMap (a : Fin 3 → k) : M23 k :=
  Matrix.of (fun i j => if i = 0 then a j else 0)

def secondMap (b : Fin 3 → k) : M23 k :=
  Matrix.of (fun i j => if i = 1 then b j else 0)

def bothMap (c : Fin 3 → k) : M23 k := Matrix.of (fun _ j => c j)

/-- Coordinates [[s,0,v],[0,t,v]]. -/
def independentForm (s t v : k) : M23 k :=
  Matrix.of (fun i j => if j = 2 then v else
    if i = 0 ∧ j = 0 then s else if i = 1 ∧ j = 1 then t else 0)

/-- Coordinates [[s,v,0],[t,0,v]]. -/
def dependentForm (s t v : k) : M23 k :=
  Matrix.of (fun i j => if j = 0 then (if i = 0 then s else t) else
    if i = 0 ∧ j = 1 then v else if i = 1 ∧ j = 2 then v else 0)

def spaceOf (F : k → k → k → M23 k) : Set (M23 k) :=
  { h | ∃ s t v : k, h = F s t v }

theorem independent_factorization (a b c : Fin 3 → k) (s t v : k) :
    s • firstMap a + t • secondMap b + v • bothMap c =
      independentForm s t v * rows3 a b c := by
  classical
  ext i j
  fin_cases i <;>
    simp [firstMap, secondMap, bothMap, independentForm, rows3,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- No auxiliary choice of kernel basis is necessary for this normal-form
    identity: take rows a, row0(g), row1(g) for the coordinate matrix. -/
theorem dependent_factorization (a : Fin 3 → k) (g : M23 k) (s t v : k) :
    s • firstMap a + t • secondMap a + v • g =
      dependentForm s t v * rows3 a (fun j => g 0 j) (fun j => g 1 j) := by
  classical
  ext i j
  fin_cases i <;>
    simp [firstMap, secondMap, dependentForm, rows3,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- A factorization through R for every action matrix, plus zero common
    kernel, forces R to be an invertible actual square matrix. -/
theorem unit_of_common_kernel_factor {T : Set (M23 k)} (R : M33 k)
    (hk : CommonKernelZero T)
    (hf : ∀ h ∈ T, ∃ B : M23 k, h = B * R) :
    IsUnit R := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply hk (x - y)
  intro h hh
  obtain ⟨B, rfl⟩ := hf h hh
  have hz : R.mulVec (x-y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

/-- Once the three-image-line independent maps are shown to span T,
    this gives the complete coordinate normalization by an invertible R. -/
theorem independent_normalization {T : Set (M23 k)}
    (a b c : Fin 3 → k) (hk : CommonKernelZero T)
    (hT : ∀ h : M23 k, h ∈ T ↔ ∃ s t v : k,
      h = s • firstMap a + t • secondMap b + v • bothMap c) :
    ∃ R : M33 k, IsUnit R ∧
      ∀ h : M23 k, h ∈ T ↔ ∃ s t v : k, h = independentForm s t v * R := by
  let R := rows3 a b c
  have H (h : M23 k) : h ∈ T ↔ ∃ s t v : k,
      h = independentForm s t v * R := by
    rw [hT h]
    constructor
    · rintro ⟨s,t,v,e⟩
      exact ⟨s,t,v,e.trans (independent_factorization a b c s t v)⟩
    · rintro ⟨s,t,v,e⟩
      exact ⟨s,t,v,e.trans (independent_factorization a b c s t v).symm⟩
  refine ⟨R, unit_of_common_kernel_factor R hk ?_, H⟩
  intro h hh
  obtain ⟨s,t,v,e⟩ := (H h).mp hh
  exact ⟨independentForm s t v,e⟩

/-- Once T has two rank-one maps with shared functional and one additional
    spanning map g, normalize it to the dependent form by a unit. -/
theorem dependent_normalization {T : Set (M23 k)}
    (a : Fin 3 → k) (g : M23 k) (hk : CommonKernelZero T)
    (hT : ∀ h : M23 k, h ∈ T ↔ ∃ s t v : k,
      h = s • firstMap a + t • secondMap a + v • g) :
    ∃ R : M33 k, IsUnit R ∧
      ∀ h : M23 k, h ∈ T ↔ ∃ s t v : k, h = dependentForm s t v * R := by
  let R := rows3 a (fun j => g 0 j) (fun j => g 1 j)
  have H (h : M23 k) : h ∈ T ↔ ∃ s t v : k,
      h = dependentForm s t v * R := by
    rw [hT h]
    constructor
    · rintro ⟨s,t,v,e⟩
      exact ⟨s,t,v,e.trans (dependent_factorization a g s t v)⟩
    · rintro ⟨s,t,v,e⟩
      exact ⟨s,t,v,e.trans (dependent_factorization a g s t v).symm⟩
  refine ⟨R, unit_of_common_kernel_factor R hk ?_, H⟩
  intro h hh
  obtain ⟨s,t,v,e⟩ := (H h).mp hh
  exact ⟨dependentForm s t v,e⟩

def extraLine (a : k) : Fin 2 → k := fun i => if i = 0 then 1 else a

/-- The independent normal form cannot realize any fourth output line.
    Line(1,a) for a neither zero nor one provides a precise obstruction
    directly in native matrix semantics, not a finite sample. -/
theorem independent_missing_fourth_line (a : k) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ¬ LineRealized (spaceOf (independentForm : k → k → k → M23 k))
      (extraLine a) := by
  classical
  rintro ⟨h, hh, ⟨x,hx⟩, hline⟩
  change ∃ s t v : k, h = independentForm s t v at hh
  obtain ⟨s,t,v,rfl⟩ := hh
  obtain ⟨b0,h0⟩ := hline (Pi.single 0 1)
  obtain ⟨b1,h1⟩ := hline (Pi.single 1 1)
  obtain ⟨b2,h2⟩ := hline (Pi.single 2 1)
  have s_eq : s = b0 := by
    simpa [independentForm,extraLine,Matrix.mulVec_single_one,Matrix.col,
      Pi.smul_apply,smul_eq_mul] using congrFun h0 0
  have b0_zero : b0 = 0 := by
    have z : 0 = b0 * a := by
      simpa [independentForm,extraLine,Matrix.mulVec_single_one,Matrix.col,
        Pi.smul_apply,smul_eq_mul] using congrFun h0 1
    exact (mul_eq_zero.mp z.symm).resolve_right ha0
  have b1_zero : b1 = 0 := by
    have z : 0 = b1 := by
      simpa [independentForm,extraLine,Matrix.mulVec_single_one,Matrix.col,
        Pi.smul_apply,smul_eq_mul] using congrFun h1 0
    exact z.symm
  have t_eq : t = b1*a := by
    simpa [independentForm,extraLine,Matrix.mulVec_single_one,Matrix.col,
      Pi.smul_apply,smul_eq_mul] using congrFun h1 1
  have v_eq : v = b2 := by
    simpa [independentForm,extraLine,Matrix.mulVec_single_one,Matrix.col,
      Pi.smul_apply,smul_eq_mul] using congrFun h2 0
  have va_eq : v = b2*a := by
    simpa [independentForm,extraLine,Matrix.mulVec_single_one,Matrix.col,
      Pi.smul_apply,smul_eq_mul] using congrFun h2 1
  have b2_zero : b2 = 0 := by
    have z : b2*(a-1) = 0 := by rw [mul_sub,va_eq.symm.trans v_eq,mul_one,sub_self]
    exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ha1)
  have hs : s = 0 := s_eq.trans b0_zero
  have ht : t = 0 := by simp [t_eq,b1_zero]
  have hv : v = 0 := v_eq.trans b2_zero
  have hg : independentForm s t v = 0 := by
    rw [hs,ht,hv]
    ext i j
    simp [independentForm]
  rw [hg,Matrix.zero_mulVec] at hx
  simpa [extraLine] using congrFun hx 0

/-- Dependent form realizes every normalized generator v, and hence
    every nonzero output line, over every field. -/
theorem dependent_realizes_all (v : Fin 2 → k) :
    LineRealized (spaceOf (dependentForm : k → k → k → M23 k)) v := by
  classical
  have eq (x : Fin 3 → k) :
      (dependentForm (v 0) (v 1) 0).mulVec x = x 0 • v := by
    ext i
    fin_cases i <;>
      simp [dependentForm,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
        Pi.smul_apply,smul_eq_mul,mul_comm]
  refine ⟨dependentForm (v 0) (v 1) 0, ?_, ⟨Pi.single 0 1, ?_⟩, ?_⟩
  · exact ⟨v 0,v 1,0,rfl⟩
  · rw [eq]
    simp
  · intro x
    exact ⟨x 0,eq x⟩

theorem dependent_common_kernel_zero :
    CommonKernelZero (spaceOf (dependentForm : k → k → k → M23 k)) := by
  classical
  intro x hx
  have h0 := hx (dependentForm 1 0 0) ⟨1,0,0,rfl⟩
  have h12 := hx (dependentForm 0 0 1) ⟨0,0,1,rfl⟩
  have hx0 : x 0 = 0 := by
    simpa [dependentForm,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h0 0
  have hx1 : x 1 = 0 := by
    simpa [dependentForm,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h12 0
  have hx2 : x 2 = 0 := by
    simpa [dependentForm,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun h12 1
  funext i
  fin_cases i <;> simp [hx0,hx1,hx2]

#print axioms independent_factorization
#print axioms dependent_factorization
#print axioms unit_of_common_kernel_factor
#print axioms independent_normalization
#print axioms dependent_normalization
#print axioms independent_missing_fourth_line
#print axioms dependent_realizes_all
#print axioms dependent_common_kernel_zero
end P029.NativeNormalForms

