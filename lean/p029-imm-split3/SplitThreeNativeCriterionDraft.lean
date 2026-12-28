/- UNCOMPILED native arbitrary-field reduction of the compatible-pair
   criterion at radical dimension two. This bridges actual matrices and
   exact realized lines, not encoded bit enumerations. It is an intermediate
   lemma toward Problem 9.1; not the complete original ring-module theorem. -/
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace P029.NativeCriterion

variable {k : Type*} [Field k] {u : Nat}

abbrev Rect (k : Type*) (u : Nat) := Matrix (Fin 2) (Fin u) k

/-- A specific whole line is the image of an action map: the normalized
    generator is attained and every output is its scalar multiple. -/
def LineRealized (T : Set (Rect k u)) (v : Fin 2 → k) : Prop :=
  ∃ h ∈ T, (∃ x : Fin u → k, h.mulVec x = v) ∧
    ∀ x : Fin u → k, ∃ a : k, h.mulVec x = a • v

def CommonKernelZero (T : Set (Rect k u)) : Prop :=
  ∀ x : Fin u → k, (∀ h ∈ T, h.mulVec x = 0) → x = 0

def Compatible (T : Set (Rect k u)) (A : Matrix (Fin u) (Fin u) k)
    (D : Matrix (Fin 2) (Fin 2) k) : Prop :=
  ∀ h ∈ T, D * h = h * A

theorem lineRealized_implies_preserved
    {T : Set (Rect k u)} {A : Matrix (Fin u) (Fin u) k}
    {D : Matrix (Fin 2) (Fin 2) k}
    (hc : Compatible T A D) {v : Fin 2 → k} (hl : LineRealized T v) :
    ∃ a : k, D.mulVec v = a • v := by
  obtain ⟨h, ht, ⟨x, hx⟩, hr⟩ := hl
  obtain ⟨a, ha⟩ := hr (A.mulVec x)
  refine ⟨a, ?_⟩
  calc
    D.mulVec v = D.mulVec (h.mulVec x) := congrArg D.mulVec hx.symm
    _ = (D * h).mulVec x := Matrix.mulVec_mulVec x D h
    _ = (h * A).mulVec x := by rw [hc h ht]
    _ = h.mulVec (A.mulVec x) := (Matrix.mulVec_mulVec x h A).symm
    _ = a • v := ha

/-- Native two-dimensional compatible-pair scalar lemma: if every nonzero
    image line is realized, and the common kernel is zero, both diagonal
    maps are the same scalar matrix. Off-diagonal module block is unrestricted. -/
theorem compatible_is_same_scalar
    {T : Set (Rect k u)}
    (hL : ∀ v : Fin 2 → k, v ≠ 0 → LineRealized T v)
    (hK : CommonKernelZero T)
    (A : Matrix (Fin u) (Fin u) k) (D : Matrix (Fin 2) (Fin 2) k)
    (hc : Compatible T A D) :
    ∃ t : k, A = t • 1 ∧ D = t • 1 := by
  classical
  let e0 : Fin 2 → k := Pi.single 0 1
  let e1 : Fin 2 → k := Pi.single 1 1
  have h0ne : e0 ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simpa [e0] using hh
  have h1ne : e1 ≠ 0 := by
    intro he
    have hh := congrFun he 1
    simpa [e1] using hh
  have hsne : e0 + e1 ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simpa [e0, e1] using hh
  obtain ⟨t0, h0⟩ := lineRealized_implies_preserved hc (hL e0 h0ne)
  obtain ⟨t1, h1⟩ := lineRealized_implies_preserved hc (hL e1 h1ne)
  obtain ⟨t, hs⟩ := lineRealized_implies_preserved hc (hL (e0 + e1) hsne)
  rw [Matrix.mulVec_add, h0, h1] at hs
  have ht0 : t0 = t := by
    simpa [e0, e1, Pi.smul_apply, smul_eq_mul] using congrFun hs 0
  have ht1 : t1 = t := by
    simpa [e0, e1, Pi.smul_apply, smul_eq_mul] using congrFun hs 1
  have d00 : D 0 0 = t := by
    simpa [e0, Matrix.mulVec_single_one, Matrix.col, ht0,
      Pi.smul_apply, smul_eq_mul] using congrFun h0 0
  have d10 : D 1 0 = 0 := by
    simpa [e0, Matrix.mulVec_single_one, Matrix.col,
      Pi.smul_apply, smul_eq_mul] using congrFun h0 1
  have d01 : D 0 1 = 0 := by
    simpa [e1, Matrix.mulVec_single_one, Matrix.col,
      Pi.smul_apply, smul_eq_mul] using congrFun h1 0
  have d11 : D 1 1 = t := by
    simpa [e1, Matrix.mulVec_single_one, Matrix.col, ht1,
      Pi.smul_apply, smul_eq_mul] using congrFun h1 1
  have hD : D = t • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        d00, d10, d01, d11]
  have hZ : ∀ h ∈ T, h * (A - t • 1) = 0 := by
    intro h hh
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← hc h hh,
      hD, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hA : A - t • 1 = 0 := by
    ext i j
    have hj : ∀ h ∈ T, h.mulVec ((A - t • 1).col j) = 0 := by
      intro h hh
      rw [← Matrix.col_mul_eq_mulVec_col, hZ h hh]
      rfl
    exact congrFun (hK _ hj) i
  exact ⟨t, sub_eq_zero.mp hA, hD⟩

/-- A nonzero common-kernel witness gives a nonzero compatible upper block
    paired with D=0, thus obstructing the original invertible-pair criterion. -/
theorem common_kernel_obstruction {T : Set (Rect k u)} (hu : 0 < u)
    {x : Fin u → k} (hn : x ≠ 0) (hx : ∀ h ∈ T, h.mulVec x = 0) :
    ∃ A : Matrix (Fin u) (Fin u) k, A ≠ 0 ∧ Compatible T A 0 := by
  classical
  let j : Fin u := ⟨0, hu⟩
  let y : Fin u → k := Pi.single j 1
  have hy : y ≠ 0 := by
    intro he
    have hh := congrFun he j
    simpa [y] using hh
  refine ⟨Matrix.vecMulVec x y, Matrix.vecMulVec_ne_zero hn hy, ?_⟩
  intro h hh
  rw [Matrix.zero_mul, Matrix.mul_vecMulVec, hx h hh, Matrix.zero_vecMulVec]

#print axioms lineRealized_implies_preserved
#print axioms compatible_is_same_scalar
#print axioms common_kernel_obstruction
end P029.NativeCriterion

