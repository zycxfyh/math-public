/- Complete invariants with the radical held fixed. -/
import FieldCoordinates
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]


theorem upper_eval (m : Markings (Tri k)) (x : H k) :
    m.val x = upperRho (coord upperMark m x) := (coord_apply upperMark m x).symm

theorem dep_eval (m : Markings (Dep k)) (x : H k) :
    m.val x = dependentRho (coord depMark m x) := (coord_apply depMark m x).symm

theorem tri_le (m n : Markings (Tri k)) (h : FixedIso m.val n.val) :
    plane (coord upperMark m) 0 ≤ plane (coord upperMark n) 0 ∧
    plane (coord upperMark m) 2 ≤ plane (coord upperMark n) 2 := by
  obtain ⟨g,hg⟩ := (marking_iso_iff_stabilizer_orbit _ triLine m n).mp h
  obtain ⟨hp,hq⟩ := (upper_stab_iff g.val).mp g.property
  have hb := upper_inverse_one _ hp
  have point (x : H k) :
      g.val.2.val * upperRho (coord upperMark m x) * (g.val.1⁻¹).val =
        upperRho (coord upperMark n x) := by
    rw [← upper_eval,← upper_eval]
    exact congrArg (fun w : Markings (Tri k) => w.val x) hg
  constructor
  · intro x hx
    rw [plane_mem] at hx ⊢
    have e := congrFun (congrFun (point x) 0) 0
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hb] at e
    simpa [upperRho,hx] using e.symm
  · intro x hx
    rw [plane_mem] at hx ⊢
    have e := congrFun (congrFun (point x) 1) 1
    simpa [upperRho,Matrix.mul_apply,Fin.sum_univ_two,hx,hq] using e.symm

theorem dep_le (m n : Markings (Dep k)) (h : FixedIso m.val n.val) :
    plane (coord depMark m) 2 ≤ plane (coord depMark n) 2 := by
  obtain ⟨g,hg⟩ := (marking_iso_iff_stabilizer_orbit _ depLine m n).mp h
  have hb := (dep_stab_structure g.val g.property).1
  intro x hx
  rw [plane_mem] at hx ⊢
  have point : g.val.2.val * dependentRho (coord depMark m x) * (g.val.1⁻¹).val =
      dependentRho (coord depMark n x) := by
    rw [← dep_eval,← dep_eval]
    exact congrArg (fun w : Markings (Dep k) => w.val x) hg
  have e := congrFun (congrFun point 0) 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,hb] at e
  simpa [dependentRho,dependentForm,hx] using e.symm

theorem tri_lift (c : AutH k) (h01 : normalMatrix c 0 1 = 0)
    (h02 : normalMatrix c 0 2 = 0) (h20 : normalMatrix c 2 0 = 0)
    (h21 : normalMatrix c 2 1 = 0) :
    ∃ P Q : M2 k, IsUnit P ∧ IsUnit Q ∧ ∀ x : H k, Q * upperRho x = upperRho (c x) * P := by
  let A := normalMatrix c
  have hd : A.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (normal_unit c))
  have hd' : A 0 0 * A 1 1 * A 2 2 ≠ 0 := by
    simpa [A,Matrix.det_fin_three,h01,h02,h20,h21,mul_assoc] using hd
  obtain ⟨hab,hz⟩ := mul_ne_zero_iff.mp hd'
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  refine ⟨!![A 1 1,-A 1 0;0,A 0 0],
    !![A 0 0 * A 1 1,A 0 0 * A 1 2;0,A 0 0 * A 2 2],?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    simpa [Matrix.det_fin_two] using mul_ne_zero hb ha
  · rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    simpa [Matrix.det_fin_two] using mul_ne_zero hab (mul_ne_zero ha hz)
  · intro x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,upperRho,Matrix.mul_apply,Fin.sum_univ_two,expand_normal,h01,h02,h20,h21] <;> ring

theorem dep_lift (c : AutH k) (h20 : normalMatrix c 2 0 = 0)
    (h21 : normalMatrix c 2 1 = 0) :
    ∃ P : M33 k, ∃ Q : M2 k, IsUnit P ∧ IsUnit Q ∧
      ∀ x : H k, Q * dependentRho x = dependentRho (c x) * P := by
  let A := normalMatrix c
  let t := A 2 2
  let d := A 0 0 * A 1 1 - A 0 1 * A 1 0
  have hd : A.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (normal_unit c))
  have ht : t*d ≠ 0 := by
    have eq : A.det = t*d := by
      simp [A,t,d,Matrix.det_fin_three,h20,h21]
      ring
    exact eq ▸ hd
  refine ⟨!![t,0,0;-A 0 2,A 0 0,A 0 1;-A 1 2,A 1 0,A 1 1],
    !![t*A 0 0,t*A 0 1;t*A 1 0,t*A 1 1],?_,?_,?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    convert ht using 1
    simp [Matrix.det_fin_three,d]
    ring
  · rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    convert mul_ne_zero (mul_ne_zero_iff.mp ht).1 ht using 1
    simp [Matrix.det_fin_two,d]
    ring
  · intro x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [t,A,dependentRho,dependentForm,Matrix.mul_apply,Fin.sum_univ_two,
        Fin.sum_univ_three,expand_normal,h20,h21] <;> ring

/-- The two planes are ordered. The first detects the common kernel and the second
    detects the common image of the corresponding singular subspaces. -/
theorem tri_iff (m n : Markings (Tri k)) : FixedIso m.val n.val ↔
    plane (coord upperMark m) 0 = plane (coord upperMark n) 0 ∧
    plane (coord upperMark m) 2 = plane (coord upperMark n) 2 := by
  constructor
  · rintro ⟨e⟩
    have h := tri_le m n ⟨e⟩
    have h' := tri_le n m ⟨e.symm⟩
    exact ⟨le_antisymm h.1 h'.1,le_antisymm h.2 h'.2⟩
  · rintro ⟨h0,h2⟩
    obtain ⟨P,Q,hp,hq,he⟩ := tri_lift _
      (plane_entry _ _ 0 1 (by decide) h0) (plane_entry _ _ 0 2 (by decide) h0)
      (plane_entry _ _ 2 0 (by decide) h2) (plane_entry _ _ 2 1 (by decide) h2)
    apply (marks_iff triLine m n).mpr
    refine ⟨P,Q,hp,hq,?_⟩
    intro x
    rw [upper_eval m,upper_eval n,he,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem dep_iff (m n : Markings (Dep k)) : FixedIso m.val n.val ↔
    plane (coord depMark m) 2 = plane (coord depMark n) 2 := by
  constructor
  · rintro ⟨e⟩
    exact le_antisymm (dep_le m n ⟨e⟩) (dep_le n m ⟨e.symm⟩)
  · intro h
    obtain ⟨P,Q,hp,hq,he⟩ := dep_lift _
      (plane_entry _ _ 2 0 (by decide) h) (plane_entry _ _ 2 1 (by decide) h)
    apply (marks_iff depLine m n).mpr
    refine ⟨P,Q,hp,hq,?_⟩
    intro x
    rw [dep_eval m,dep_eval n,he,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem tri_onto (P Q : Submodule k (H k))
    (hp : Module.finrank k P = 2) (hq : Module.finrank k Q = 2) (hne : P ≠ Q) :
    ∃ m : Markings (Tri k), plane (coord upperMark m) 0 = P ∧ plane (coord upperMark m) 2 = Q := by
  obtain ⟨c,hc⟩ := realize_pair P Q hp hq hne
  exact ⟨remark upperMark c,by rw [coord_remark]; exact hc⟩

theorem dep_onto (P : Submodule k (H k)) (hp : Module.finrank k P = 2) :
    ∃ m : Markings (Dep k), plane (coord depMark m) 2 = P := by
  obtain ⟨c,hc⟩ := realize_plane P hp
  exact ⟨remark depMark c,by rw [coord_remark]; exact hc⟩

#print axioms tri_iff
#print axioms dep_iff
#print axioms tri_onto
#print axioms dep_onto
end P029.FieldExtension
