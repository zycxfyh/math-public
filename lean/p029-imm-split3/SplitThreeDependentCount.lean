/- Native dependent-space stabilizer bijection, arbitrary finite field.
   Its cardinal theorem consumes the actual subgroup, not a bit count. -/
import SplitThreeDependentStabilizer
set_option autoImplicit false
namespace P029.DependentCount
open P029.NativeCriterion P029.NativeNormalForms P029.SplitRing P029.ActualCases
open P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers P029.DependentStab
variable {k : Type*} [Field k]

abbrev DepParams (k : Type*) [Field k] :=
  GL2 k × kˣ × kˣ × (Fin 2 → k)

def depLower (d : DepParams k) : GL2 k :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) d.2.2.1 * d.1⁻¹

def depB (d : DepParams k) : M33 k :=
  !![d.2.1.val,0,0;
    d.2.2.2 0,(depLower d).val 0 0,(depLower d).val 0 1;
    d.2.2.2 1,(depLower d).val 1 0,(depLower d).val 1 1]

theorem depB_low (d : DepParams k) : lowBlock (depB d)=(depLower d).val := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def depBunit (d : DepParams k) : GL3 k :=
  Matrix.GeneralLinearGroup.mk'' (depB d) (by
    rw [det_block _ rfl rfl,depB_low]
    exact d.2.1.isUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mp (depLower d).isUnit))

theorem depQlow (d : DepParams k) : d.1.val*lowBlock (depB d)=d.2.2.1.val • 1 := by
  rw [depB_low,depLower,Units.val_mul,scalar_matrix_eq_smul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one]

noncomputable def pack (d : DepParams k) : SpaceStab (depT : Submodule k (M23 k)) :=
  ⟨((depBunit d)⁻¹,d.1),by
    apply dep_stab_of_structure _ d.2.2.1.val
    · change (((depBunit d)⁻¹)⁻¹).val 0 1=0
      rw [inv_inv]; rfl
    · change (((depBunit d)⁻¹)⁻¹).val 0 2=0
      rw [inv_inv]; rfl
    · change d.1.val*lowBlock (((depBunit d)⁻¹)⁻¹).val=d.2.2.1.val • 1
      rw [inv_inv]
      exact depQlow d⟩

def blockCoeff (g : SpaceStab (depT : Submodule k (M23 k))) : k :=
  (g.val.2.val*lowBlock (g.val.1⁻¹).val) 0 0

theorem coeff_formula (g : SpaceStab (depT : Submodule k (M23 k))) :
    blockCoeff g≠0 ∧ g.val.2.val*lowBlock (g.val.1⁻¹).val=blockCoeff g • 1 := by
  obtain ⟨_,_,_,c,hc,he⟩ := dep_stab_structure g.val g.property
  have hh : blockCoeff g=c := by
    simpa [blockCoeff,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun he 0) 0
  rw [hh]
  exact ⟨hc,he⟩

def unpack (g : SpaceStab (depT : Submodule k (M23 k))) : DepParams k :=
  (g.val.2,
    Units.mk0 ((g.val.1⁻¹).val 0 0) (dep_stab_structure g.val g.property).2.2.1,
    Units.mk0 (blockCoeff g) (coeff_formula g).1,
    ![(g.val.1⁻¹).val 1 0,(g.val.1⁻¹).val 2 0])

theorem unpack_low (g : SpaceStab (depT : Submodule k (M23 k))) :
    lowBlock (g.val.1⁻¹).val=(depLower (unpack g)).val := by
  have he := (coeff_formula g).2
  calc
    _ = (g.val.2⁻¹).val*(g.val.2.val*lowBlock (g.val.1⁻¹).val) := by
      rw [← Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]
    _ = _ := by
      rw [he,Matrix.mul_smul,Matrix.mul_one]
      change blockCoeff g • (g.val.2⁻¹).val=
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (blockCoeff g) (coeff_formula g).1) * g.val.2⁻¹).val
      rw [Units.val_mul,scalar_matrix_eq_smul,Matrix.smul_mul,Matrix.one_mul]
      rfl

noncomputable def dependent_stab_equiv :
    SpaceStab (depT : Submodule k (M23 k)) ≃ DepParams k where
  toFun := unpack
  invFun := pack
  left_inv g := by
    have hb01 := (dep_stab_structure g.val g.property).1
    have hb02 := (dep_stab_structure g.val g.property).2.1
    have hl := unpack_low g
    have hb : depB (unpack g)=(g.val.1⁻¹).val := by
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hb01.symm
      · exact hb02.symm
      · rfl
      · exact (congrFun (congrFun hl 0) 0).symm
      · exact (congrFun (congrFun hl 0) 1).symm
      · rfl
      · exact (congrFun (congrFun hl 1) 0).symm
      · exact (congrFun (congrFun hl 1) 1).symm
    have hu : depBunit (unpack g)=g.val.1⁻¹ := Units.ext hb
    apply Subtype.ext
    apply Prod.ext
    · change (depBunit (unpack g))⁻¹=g.val.1
      rw [hu,inv_inv]
    · rfl
  right_inv d := by
    have hB : ((pack d).val.1⁻¹).val=depB d := by
      change (((depBunit d)⁻¹)⁻¹).val=depB d
      rw [inv_inv]
      rfl
    have hc : blockCoeff (pack d)=d.2.2.1.val := by
      unfold blockCoeff
      rw [hB]
      change (d.1.val*lowBlock (depB d)) 0 0=d.2.2.1.val
      rw [depQlow]
      simp [Matrix.smul_apply,smul_eq_mul]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Units.ext
        change ((pack d).val.1⁻¹).val 0 0=d.2.1.val
        rw [hB]
        rfl
      · apply Prod.ext
        · apply Units.ext
          exact hc
        · funext i
          fin_cases i
          · change ((pack d).val.1⁻¹).val 1 0=d.2.2.2 0
            rw [hB]
            rfl
          · change ((pack d).val.1⁻¹).val 2 0=d.2.2.2 1
            rw [hB]
            rfl

theorem dependent_stabilizer_card [Fintype k] :
    Nat.card (SpaceStab (depT : Submodule k (M23 k))) =
      Nat.card (GL2 k)*(Nat.card kˣ)^2*(Nat.card k)^2 := by
  rw [Nat.card_congr dependent_stab_equiv]
  simp [DepParams,Nat.card_prod,Nat.card_fun]
  ring

theorem dependent_binary_class_count :
    Nat.card (FixedClasses (depT : Submodule (ZMod 2) (M23 (ZMod 2))))=7 := by
  let T := (depT : Submodule (ZMod 2) (M23 (ZMod 2)))
  have hm : Set.range (dependentRho : H (ZMod 2) →ₗ[ZMod 2] Rect (ZMod 2) 3)=(↑T : Set (M23 (ZMod 2))) := rfl
  let m : Markings T := ⟨dependentRho,dependentRho_injective,hm⟩
  have hT : (↑T : Set (M23 (ZMod 2))) = spaceOf (dependentForm : ZMod 2 → ZMod 2 → ZMod 2 → M23 (ZMod 2)) :=
    hm.symm.trans dependentRho_range
  have hL : ∀ w : W (ZMod 2),w≠0 → LineRealized (↑T : Set (M23 (ZMod 2))) w := by
    rw [hT]
    exact fun w _=>dependent_realizes_all w
  have hK : CommonKernelZero (↑T : Set (M23 (ZMod 2))) := by rw [hT]; exact dependent_common_kernel_zero
  have hS : Nat.card (SpaceStab T)=24 := by
    change Nat.card (SpaceStab (depT : Submodule (ZMod 2) (M23 (ZMod 2))))=24
    rw [dependent_stabilizer_card,Matrix.card_GL_field,Nat.card_units]
    norm_num [Nat.card_eq_fintype_card,ZMod.card,Fin.prod_univ_succ]
  exact binary_classes_of_native_stabilizer T m hL hK 24 (by decide) hS

#print axioms dependent_stab_equiv
#print axioms dependent_stabilizer_card
#print axioms dependent_binary_class_count
end P029.DependentCount
