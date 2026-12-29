/- Proportional determinant forms classify the trace-zero family. -/
import FieldTraceFrame
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]


theorem trace_square (x : H k) :
    traceRho x * traceRho x = (-(traceRho x).det) • (1 : M2 k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceRho,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two] <;> ring

theorem trace_units (c : AutH k) (r : k) (hr : r ≠ 0)
    (h : ∀ x, (traceRho (c x)).det = r * (traceRho x).det) :
    ∃ P Q : M2 k, IsUnit P ∧ IsUnit Q ∧
      ∀ x : H k, Q * traceRho x = traceRho (c x) * P := by
  let Y := traceRho.comp c.toLinearMap
  let e : Fin 3 → H k := fun i => Pi.single i 1
  let A := Y (e 1)
  let B := Y (e 2)
  let D := Y (e 0)
  have sq (x : H k) : Y x * Y x = (r*(x 0*x 0+x 1*x 2)) • (1 : M2 k) := by
    change traceRho (c x) * traceRho (c x) = _
    rw [trace_square,h]
    congr 1
    simp [traceRho,Matrix.det_fin_two]
    ring
  have ha : A*A = 0 := by simpa [A,e] using sq (e 1)
  have hb : B*B = 0 := by simpa [B,e] using sq (e 2)
  have hd : D*D = r • (1 : M2 k) := by simpa [D,e] using sq (e 0)
  have hab : A*B+B*A = r • (1 : M2 k) := by
    have z : (A+B)*(A+B) = r • (1 : M2 k) := by
      simpa [A,B,e,map_add] using sq (e 1+e 2)
    rw [add_comm]
    simpa only [add_mul,mul_add,ha,hb,add_zero,zero_add] using z
  have hda : D*A+A*D = 0 := by
    have z : (D+A)*(D+A) = r • (1 : M2 k) := by
      simpa [D,A,e,map_add] using sq (e 0+e 1)
    rw [add_mul,mul_add,mul_add,hd,ha,add_zero,add_assoc] at z
    exact add_left_cancel (z.trans (add_zero _).symm)
  have hdb : D*B+B*D = 0 := by
    have z : (D+B)*(D+B) = r • (1 : M2 k) := by
      simpa [D,B,e,map_add] using sq (e 0+e 2)
    rw [add_mul,mul_add,mul_add,hd,hb,add_zero,add_assoc] at z
    exact add_left_cancel (z.trans (add_zero _).symm)
  obtain ⟨u,v,d,hn,dd,hp,au,av,bu,bv,du,dv⟩ := trace_frame A B D r hr ha hb hd hab hda hdb
  let P := columns u (d • v)
  let Q := d • P
  have hq : IsUnit Q := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    have np := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    change IsUnit (d • P).det
    rw [Matrix.det_smul,isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hn) np
  refine ⟨P,Q,hp,hq,?_⟩
  intro x
  have ex : Y x = x 0 • D + x 1 • A + x 2 • B := by
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext i
      fin_cases i <;> simp [e]
    conv => lhs; rw [hx,map_add,map_add,map_smul,map_smul,map_smul]
  change Q * traceRho x = Y x * columns u (d • v)
  rw [ex,add_mul,add_mul,Matrix.smul_mul (x 0),Matrix.smul_mul (x 1),Matrix.smul_mul (x 2),
    mul_columns,mul_columns,mul_columns,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
    au,av,bu,bv,du,dv,← dd]
  ext i j
  fin_cases j <;>
    simp [P,Q,columns,traceRho,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem trace_eval (m : Markings (Tr k)) (x : H k) :
    m.val x = traceRho (coord traceMark m x) := (coord_apply traceMark m x).symm

theorem trace_iff (m n : Markings (Tr k)) : FixedIso m.val n.val ↔
    ∃ r : k, r ≠ 0 ∧ ∀ x, (n.val x).det = r * (m.val x).det := by
  rw [marks_iff trLine]
  constructor
  · rintro ⟨P,Q,hp,hq,h⟩
    have np := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hp)
    have nq := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hq)
    refine ⟨Q.det/P.det,div_ne_zero nq np,?_⟩
    intro x
    have he := congrArg Matrix.det (h x)
    rw [Matrix.det_mul,Matrix.det_mul] at he
    rw [div_mul_eq_mul_div,eq_div_iff np,he]
  · rintro ⟨r,hr,h⟩
    let c := (coord traceMark m).symm.trans (coord traceMark n)
    have hc (x : H k) : (traceRho (c x)).det = r * (traceRho x).det := by
      have he := h ((coord traceMark m).symm x)
      rw [trace_eval n,trace_eval m,LinearEquiv.apply_symm_apply] at he
      exact he
    obtain ⟨P,Q,hp,hq,he⟩ := trace_units c r hr hc
    refine ⟨P,Q,hp,hq,?_⟩
    intro x
    rw [trace_eval m,trace_eval n,he]
    simp [c]

def splitForm (z : H k) := -(z 0)^2 - z 1*z 2

theorem trace_det (m : Markings (Tr k)) (x : H k) :
    (m.val x).det = splitForm (coord traceMark m x) := by
  rw [trace_eval]
  simp [traceRho,splitForm,Matrix.det_fin_two]
  ring

theorem trace_onto (c : AutH k) :
    ∃ m : Markings (Tr k), ∀ x, (m.val x).det = splitForm (c x) :=
  ⟨remark traceMark c,fun x => by rw [trace_det,coord_remark]⟩

#print axioms trace_iff
#print axioms trace_det
#print axioms trace_onto
end P029.FieldExtension
