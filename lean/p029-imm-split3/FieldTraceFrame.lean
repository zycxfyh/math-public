/- A frame for a scaled pair of matrix units, valid in characteristic two as well. -/
import FieldCoordinates
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]


def columns (u v : W k) : M2 k := Matrix.of fun i j => ![u i,v i] j

theorem columns_vec (u v x : W k) :
    (columns u v).mulVec x = x 0 • u + x 1 • v := by
  ext i
  simp [columns,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

theorem mul_columns (M : M2 k) (u v : W k) :
    M * columns u v = columns (M.mulVec u) (M.mulVec v) := by
  ext i j
  fin_cases j <;> simp [columns,Matrix.mulVec,Matrix.mul_apply,dotProduct,Fin.sum_univ_two]

theorem columns_unit (B : M2 k) (u v w : W k) (hv : v ≠ 0) (hw : w ≠ 0)
    (h1 : B.mulVec u = w) (h2 : B.mulVec v = 0) : IsUnit (columns u v) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [columns_vec,columns_vec] at h
  have he := congrArg B.mulVec h
  rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Matrix.mulVec_smul,Matrix.mulVec_smul,h1,h2,smul_zero,smul_zero,add_zero,add_zero] at he
  have h0 : x 0 = y 0 := smul_left_injective k hw he
  rw [h0] at h
  have h1' : x 1 = y 1 := smul_left_injective k hv (add_left_cancel h)
  ext i
  fin_cases i
  · exact h0
  · exact h1'

theorem column_exists (B : M2 k) (hb : B ≠ 0) : ∃ x : W k, B.mulVec x ≠ 0 := by
  by_contra! he
  apply hb
  ext i j
  have h := he (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h i

theorem trace_frame (A B D : M2 k) (r : k) (hr : r ≠ 0)
    (ha : A*A = 0) (hb : B*B = 0) (hd : D*D = r • (1 : M2 k))
    (hab : A*B+B*A = r • (1 : M2 k))
    (hda : D*A+A*D = 0) (hdb : D*B+B*D = 0) :
    ∃ (u v : W k) (d : k), d ≠ 0 ∧ d*d = r ∧
      IsUnit (columns u (d • v)) ∧ A.mulVec u = 0 ∧ A.mulVec v = u ∧
      B.mulVec u = r • v ∧ B.mulVec v = 0 ∧
      D.mulVec u = d • u ∧ D.mulVec v = (-d) • v := by
  have hbn : B ≠ 0 := by
    intro h
    have he := congrFun (congrFun hab 0) 0
    simp [h] at he
    exact hr he.symm
  obtain ⟨x,hx⟩ := column_exists B hbn
  let v := B.mulVec x
  let u := A.mulVec v
  have hv : v ≠ 0 := hx
  have hrv : r • v ≠ 0 := smul_ne_zero hr hv
  have bv : B.mulVec v = 0 := by
    unfold v
    rw [Matrix.mulVec_mulVec,hb,Matrix.zero_mulVec]
  have au : A.mulVec u = 0 := by
    unfold u
    rw [Matrix.mulVec_mulVec,ha,Matrix.zero_mulVec]
  have bu : B.mulVec u = r • v := by
    have h := congrArg (fun M : M2 k => M.mulVec v) hab
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,bv,
      Matrix.mulVec_zero,zero_add,Matrix.smul_mulVec,Matrix.one_mulVec] at h
    exact h
  have bd : B.mulVec (D.mulVec v) = 0 := by
    have h := congrArg (fun M : M2 k => M.mulVec v) hdb
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,bv,
      Matrix.mulVec_zero,zero_add,Matrix.zero_mulVec] at h
    exact h
  have hs := columns_unit B u v (r • v) hv hrv bu bv
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hs (D.mulVec v)
  rw [columns_vec] at hy
  have hy0 := congrArg B.mulVec hy
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,bu,bv,smul_zero,add_zero,bd] at hy0
  have hz := (smul_eq_zero.mp hy0).resolve_right hrv
  rw [hz,zero_smul,zero_add] at hy
  let d := -y 1
  have dv : D.mulVec v = (-d) • v := by simpa [d] using hy.symm
  have dd : d*d = r := by
    have h : D.mulVec (D.mulVec v) = r • v := by
      rw [Matrix.mulVec_mulVec,hd,Matrix.smul_mulVec,Matrix.one_mulVec]
    rw [dv,Matrix.mulVec_smul,dv,smul_smul,neg_mul_neg] at h
    exact smul_left_injective k hv h
  have hn : d ≠ 0 := by intro h; exact hr (by rw [← dd,h,zero_mul])
  have du : D.mulVec u = d • u := by
    have h := congrArg (fun M : M2 k => M.mulVec v) hda
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      dv,Matrix.mulVec_smul,neg_smul,Matrix.zero_mulVec,← sub_eq_add_neg,sub_eq_zero] at h
    exact h
  refine ⟨u,v,d,hn,dd,?_,au,rfl,bu,bv,du,dv⟩
  exact columns_unit B u (d • v) (r • v) (smul_ne_zero hn hv) hrv bu
    (by rw [Matrix.mulVec_smul,bv,smul_zero])

#print axioms trace_frame
end P029.FieldExtension
