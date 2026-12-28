/- The dependent (3,2) native space stabilizer, for arbitrary fields.
   Exact block constraints are derived from actual action matrices. -/
import SplitThreeHyperplaneClassCounts

set_option autoImplicit false
namespace P029.DependentStab
open P029.NativeCriterion P029.NativeNormalForms P029.SplitRing P029.ActualCases
open P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers

variable {k : Type*} [Field k]
abbrev GL3 (k : Type*) [Field k] := (M33 k)ˣ

def depT : Submodule k (M23 k) := (dependentRho : H k →ₗ[k] Rect k 3).range

theorem dep_mem (h : M23 k) : h∈depT ↔ ∃ s t v : k,h=dependentForm s t v := by
  change h∈Set.range (dependentRho : H k →ₗ[k] Rect k 3) ↔ _
  rw [dependentRho_range]
  rfl

def lowBlock (B : M33 k) : M2 k :=
  !![B 1 1,B 1 2;B 2 1,B 2 2]

theorem det_block (B : M33 k) (b01:B 0 1=0) (b02:B 0 2=0) :
    B.det=B 0 0*(lowBlock B).det := by
  rw [Matrix.det_fin_three,lowBlock,Matrix.det_fin_two]
  simp [b01,b02]
  ring

theorem forward_stabilizes {u : Nat} (T : Submodule k (Rect k u)) (g : LR k u)
    (hf : ∀ h∈T,g • h∈T) : g∈SpaceStab T := by
  let f : T →ₗ[k] T :=
    ((onLinear g).comp T.subtype).codRestrict T
      (fun h=>hf h.val h.property)
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (matrix_action_injective g (congrArg Subtype.val h))
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  intro h
  constructor
  · exact hf h
  · intro hh
    obtain ⟨a,ha⟩ := hs ⟨g • h,hh⟩
    have he : g • a.val=g • h := congrArg Subtype.val ha
    exact (matrix_action_injective g he) ▸ a.property

theorem dep_stab_structure (g : LR k 3) (hg : g∈SpaceStab (depT : Submodule k (M23 k))) :
    let B := (g.1⁻¹).val
    let Q := g.2.val
    B 0 1=0 ∧ B 0 2=0 ∧ B 0 0≠0 ∧
      ∃ c : k,c≠0 ∧ Q*lowBlock B=c • 1 := by
  classical
  dsimp
  let B := (g.1⁻¹).val
  let Q := g.2.val
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr g.2.isUnit (Pi.single 0 1)
  have hx0 : Q 0 0*x 0+Q 0 1*x 1=1 := by
    simpa [Q,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun hx 0
  have hx1 : Q 1 0*x 0+Q 1 1*x 1=0 := by
    simpa [Q,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun hx 1
  have h0 : dependentForm (x 0) (x 1) 0∈depT :=
    (dep_mem _).mpr ⟨_,_,_,rfl⟩
  have hQ : Q*dependentForm (x 0) (x 1) 0=dependentForm 1 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dependentForm,Matrix.mul_apply,Fin.sum_univ_two,hx0,hx1]
  obtain ⟨s,t,v,he⟩ := (dep_mem _).mp ((hg _).mp h0)
  change Q*dependentForm (x 0) (x 1) 0*B=dependentForm s t v at he
  rw [hQ] at he
  have hv : v=0 := by
    have hh := congrFun (congrFun he 1) 2
    simpa [dependentForm,Matrix.mul_apply,Fin.sum_univ_three] using hh.symm
  have b01 : B 0 1=0 := by
    have hh := congrFun (congrFun he 0) 1
    simpa [dependentForm,Matrix.mul_apply,Fin.sum_univ_three,hv] using hh
  have b02 : B 0 2=0 := by
    have hh := congrFun (congrFun he 0) 2
    simpa [dependentForm,Matrix.mul_apply,Fin.sum_univ_three] using hh
  have hdet : B.det≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (g.1⁻¹).isUnit)
  have hprod : B 0 0*(lowBlock B).det≠0 := by rw [← det_block B b01 b02]; exact hdet
  have a0 : B 0 0≠0 := fun h=>hprod (by rw [h,zero_mul])
  have dl : (lowBlock B).det≠0 := fun h=>hprod (by rw [h,mul_zero])
  have hL : IsUnit (lowBlock B) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr dl)
  have h2 : dependentForm (0:k) 0 1∈depT := (dep_mem _).mpr ⟨0,0,1,rfl⟩
  obtain ⟨s',t',c,hc⟩ := (dep_mem _).mp ((hg _).mp h2)
  change Q*dependentForm (0:k) 0 1*B=dependentForm s' t' c at hc
  have hQL : Q*lowBlock B=c • 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · have h := congrFun (congrFun hc 0) 1
      simpa [lowBlock,dependentForm,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using h
    · have h := congrFun (congrFun hc 0) 2
      simpa [lowBlock,dependentForm,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using h
    · have h := congrFun (congrFun hc 1) 1
      simpa [lowBlock,dependentForm,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using h
    · have h := congrFun (congrFun hc 1) 2
      simpa [lowBlock,dependentForm,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] using h
  have cn : c≠0 := by
    intro hh
    have h := g.2.isUnit.mul hL
    change IsUnit (Q*lowBlock B) at h
    rw [hQL,hh,zero_smul] at h
    exact not_isUnit_zero h
  exact ⟨b01,b02,a0,c,cn,hQL⟩

theorem dep_stab_of_structure (g : LR k 3) (c : k)
    (b01:(g.1⁻¹).val 0 1=0) (b02:(g.1⁻¹).val 0 2=0)
    (hQL:g.2.val*lowBlock (g.1⁻¹).val=c • 1) :
    g∈SpaceStab (depT : Submodule k (M23 k)) := by
  apply forward_stabilizes
  intro h hh
  obtain ⟨s,t,v,rfl⟩ := (dep_mem h).mp hh
  apply (dep_mem _).mpr
  let B := (g.1⁻¹).val
  let Q := g.2.val
  let z := Q.mulVec ![s*B 0 0+v*B 1 0,t*B 0 0+v*B 2 0]
  refine ⟨z 0,z 1,v*c,?_⟩
  change Q*dependentForm s t v*B=dependentForm (z 0) (z 1) (v*c)
  have b01' : B 0 1=0 := b01
  have b02' : B 0 2=0 := b02
  have q00 : Q 0 0*B 1 1+Q 0 1*B 2 1=c := by
    simpa [Q,B,lowBlock,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun hQL 0) 0
  have q01 : Q 0 0*B 1 2+Q 0 1*B 2 2=0 := by
    simpa [Q,B,lowBlock,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun hQL 0) 1
  have q10 : Q 1 0*B 1 1+Q 1 1*B 2 1=0 := by
    simpa [Q,B,lowBlock,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun hQL 1) 0
  have q11 : Q 1 0*B 1 2+Q 1 1*B 2 2=c := by
    simpa [Q,B,lowBlock,Matrix.mul_apply,Fin.sum_univ_two] using congrFun (congrFun hQL 1) 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dependentForm,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,
      z,Matrix.mulVec,dotProduct,b01',b02']
  all_goals first | (linear_combination v*q00; done) | (linear_combination v*q01; done) |
    (linear_combination v*q10; done) | (linear_combination v*q11; done) | (ring; done)

#print axioms forward_stabilizes
#print axioms dep_stab_structure
#print axioms dep_stab_of_structure
end P029.DependentStab
