/- Native scalar-stabilizer cardinality and orbit count for one actual
   fixed action space. Uncompiled candidate. Concrete SpaceStab orders
   still require the native stabilizer-structure/encoding bridge. -/
import SplitThreeMarkingOrbits
import SplitThreeF2Draft

set_option autoImplicit false
open scoped BigOperators
namespace P029.FixedMarkingCount
open P029.NativeCriterion P029.SplitRing P029.FixedRingIso P029.MarkingOrbits
variable {k : Type*} [Field k] {u : Nat}

def scalarPair (a : kˣ) : LR k u :=
  (Matrix.GeneralLinearGroup.scalar (Fin u) a,
   Matrix.GeneralLinearGroup.scalar (Fin 2) a)

theorem scalar_matrix_eq_smul (n : Nat) (a : kˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) a).val =
      (a.val • (1 : Matrix (Fin n) (Fin n) k)) := by
  change Matrix.scalar (Fin n) a.val=a.val • 1
  rw [Matrix.scalar_apply]
  ext i j
  by_cases h:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,h]

theorem scalar_pair_acts_trivially (a : kˣ) (h : Rect k u) :
    scalarPair (u:=u) a • h=h := by
  change (Matrix.GeneralLinearGroup.scalar (Fin 2) a).val*h*
    ((Matrix.GeneralLinearGroup.scalar (Fin u) a)⁻¹).val=h
  rw [← map_inv,scalar_matrix_eq_smul,scalar_matrix_eq_smul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

def scalarSpaceStab (T : Submodule k (Rect k u)) (a : kˣ) : SpaceStab T :=
  ⟨scalarPair a,fun h=>by rw [scalar_pair_acts_trivially]⟩

def scalarMarkStab (T : Submodule k (Rect k u)) (m : Markings T) (a : kˣ) :
    MulAction.stabilizer (SpaceStab T) m :=
  ⟨scalarSpaceStab T a,by
    change scalarSpaceStab T a • m=m
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    exact scalar_pair_acts_trivially a (m.val h)⟩

/-- Pointwise stabilizer of ANY good marking is exactly kˣ. Thus the size
    of the space stabilizer itself is not the size of the pointwise kernel. -/
noncomputable def pointwiseStabEquivUnits (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) (m : Markings T) :
    kˣ ≃ MulAction.stabilizer (SpaceStab T) m :=
  Equiv.ofBijective (scalarMarkStab T m) ⟨by
    intro a b h
    apply Units.ext
    have he := congrArg
      (fun x : MulAction.stabilizer (SpaceStab T) m=>x.val.val.2.val 0 0) h
    change (Matrix.GeneralLinearGroup.scalar (Fin 2) a).val 0 0 =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) b).val 0 0 at he
    simpa [scalar_matrix_eq_smul,Matrix.smul_apply,smul_eq_mul] using he,
    by
      intro g
      obtain ⟨t,ht,hP,hQ⟩ := pointwise_stabilizer_scalar T hL hK m g.val g.property
      refine ⟨Units.mk0 t ht,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        change (Matrix.GeneralLinearGroup.scalar (Fin u) (Units.mk0 t ht)).val=g.val.val.1.val
        rw [scalar_matrix_eq_smul,hP]
        rfl
      · apply Units.ext
        change (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 t ht)).val=g.val.val.2.val
        rw [scalar_matrix_eq_smul,hQ]
        rfl⟩

/-- Postcomposition by one reference marking identifies all markings with
    native automorphisms of the three-dimensional H. -/
noncomputable def markingsEquivGL3 (T : Submodule k (Rect k u)) (m : Markings T) :
    Markings T ≃ Matrix.GeneralLinearGroup (Fin 3) k :=
  let e := markingEquiv T m
  let autEquiv : (H k ≃ₗ[k] T) ≃ (H k ≃ₗ[k] H k) :=
    { toFun := fun f=>f.trans e.symm
      invFun := fun f=>f.trans e
      left_inv := by intro f; ext x; simp
      right_inv := by intro f; ext x; simp }
  (markingEquiv T).trans (autEquiv.trans
    ((Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k (H k))).toEquiv.symm))

abbrev FixedClasses (T : Submodule k (Rect k u)) :=
  Quotient (MulAction.orbitRel (SpaceStab T) (Markings T))

/-- Abstract native class formula multiplication relation. This uses the
    actual orbit quotient and actual native stabilizers, not an oracle. -/
theorem marking_class_card_relation [Fintype k]
    (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) :
    Nat.card (Markings T)*Nat.card kˣ =
      Nat.card (FixedClasses T)*Nat.card (SpaceStab T) := by
  classical
  let G := SpaceStab T
  let X := Markings T
  let Ω := FixedClasses T
  letI : Finite X := Finite.of_injective
    (fun m : X => (m.val : H k → Rect k u))
    (fun a b h=>Subtype.ext (LinearMap.ext (congrFun h)))
  letI : Fintype X := Fintype.ofFinite X
  letI : Fintype Ω := Fintype.ofFinite Ω
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype kˣ := Fintype.ofFinite kˣ
  letI (m : X) : Fintype (MulAction.stabilizer G m) := Fintype.ofFinite _
  letI (o : Ω) : Fintype (G ⧸ MulAction.stabilizer G o.out) := Fintype.ofFinite _
  letI (m : X) : Fintype (MulAction.orbit G m) := Fintype.ofFinite _
  change Nat.card X * Nat.card kˣ=Nat.card Ω * Nat.card G
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have hsplit : Fintype.card X =
      ∑ o : Ω,Fintype.card (G ⧸ MulAction.stabilizer G o.out) := by
    rw [Fintype.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X),
      Fintype.card_sigma]
  have each (o : Ω) :
      Fintype.card (G ⧸ MulAction.stabilizer G o.out)*Fintype.card kˣ=Fintype.card G := by
    have hs := Fintype.card_congr (pointwiseStabEquivUnits T hL hK o.out)
    rw [hs,← Fintype.card_congr (MulAction.orbitEquivQuotientStabilizer G o.out)]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G o.out
  rw [hsplit,Finset.sum_mul]
  simp [each]

theorem marking_class_card_formula [Fintype k]
    (T : Submodule k (Rect k u)) (m : Markings T)
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) :
    (∏ i : Fin 3,(Fintype.card k^3-Fintype.card k^i.val))*Nat.card kˣ =
      Nat.card (FixedClasses T)*Nat.card (SpaceStab T) := by
  have h := marking_class_card_relation T hL hK
  rw [Nat.card_congr (markingsEquivGL3 T m),Matrix.card_GL_field] at h
  exact h

/-- The exact native fixed-R class count once an actual space stabilizer
    has been counted. A numeric code count alone cannot supply hS. -/
theorem binary_classes_of_native_stabilizer
    (T : Submodule (ZMod 2) (Rect (ZMod 2) u)) (m : Markings T)
    (hL : ∀ w : W (ZMod 2),w≠0 → LineRealized (T : Set (Rect (ZMod 2) u)) w)
    (hK : CommonKernelZero (T : Set (Rect (ZMod 2) u)))
    (s : Nat) (hs : 0<s) (hS : Nat.card (SpaceStab T)=s) :
    Nat.card (FixedClasses T)=168/s := by
  have h := marking_class_card_formula T m hL hK
  have hGL : (∏ i : Fin 3,(Fintype.card (ZMod 2)^3-Fintype.card (ZMod 2)^i.val))=168 := by
    norm_num [ZMod.card,Fin.prod_univ_succ]
  have hunit : Nat.card (ZMod 2)ˣ=1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card]
  rw [hGL,hunit,mul_one,hS] at h
  exact Nat.eq_div_of_mul_eq_right hs.ne' (by simpa [mul_comm] using h.symm)

#print axioms pointwiseStabEquivUnits
#print axioms markingsEquivGL3
#print axioms marking_class_card_relation
#print axioms marking_class_card_formula
#print axioms binary_classes_of_native_stabilizer
end P029.FixedMarkingCount
