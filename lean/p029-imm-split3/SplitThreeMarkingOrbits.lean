/- P029 fixed-ring marking quotients by the native left/right matrix-unit
   group. Uncompiled candidate. This is the actual orbit relation, not
   the arithmetic expression 107. No change to H's coordinates. -/
import SplitThreeFixedRingIso
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
set_option autoImplicit false
namespace P029.MarkingOrbits
open P029.NativeCriterion P029.SplitRing P029.FixedRingIso
variable {k : Type*} [Field k] {u : Nat}

abbrev LR (k : Type*) [Field k] (u : Nat) :=
  (Matrix (Fin u) (Fin u) k)ˣ × (Matrix (Fin 2) (Fin 2) k)ˣ

def onMatrix (g : LR k u) (h : Rect k u) : Rect k u :=
  g.2.val*h*(g.1⁻¹).val

instance actionMatrix : MulAction (LR k u) (Rect k u) where
  smul := onMatrix
  one_smul h := by
    change onMatrix 1 h=h
    simp [onMatrix]
  mul_smul g g' h := by
    change onMatrix (g*g') h=onMatrix g (onMatrix g' h)
    simp [onMatrix,Matrix.mul_assoc,mul_inv_rev]

theorem matrix_smul_eq (g : LR k u) (h : Rect k u) : g • h=onMatrix g h := rfl

def onLinear (g : LR k u) : Rect k u →ₗ[k] Rect k u where
  toFun := onMatrix g
  map_add' a b := by simp [onMatrix,Matrix.mul_add,Matrix.add_mul]
  map_smul' r h := by simp [onMatrix,Matrix.mul_smul,Matrix.smul_mul]

def onMark (g : LR k u) (rho : Mark k u) : Mark k u := (onLinear g).comp rho

instance actionMarks : MulAction (LR k u) (Mark k u) where
  smul := onMark
  one_smul rho := by
    apply LinearMap.ext
    intro h
    exact one_smul (LR k u) (rho h)
  mul_smul g g' rho := by
    apply LinearMap.ext
    intro h
    exact mul_smul g g' (rho h)

theorem mark_smul_apply (g : LR k u) (rho : Mark k u) (h : H k) :
    (g • rho) h=g • (rho h) := rfl

theorem marked_equiv_iff_native_orbit (rho sigma : Mark k u) :
    MarkedEquivalent rho sigma ↔ ∃ g : LR k u,g • rho=sigma := by
  constructor
  · rintro ⟨P,Q,⟨p,rfl⟩,⟨q,rfl⟩,hc⟩
    refine ⟨(p,q),?_⟩
    apply LinearMap.ext
    intro h
    change q.val*rho h*(p⁻¹).val=sigma h
    rw [hc,Matrix.mul_assoc,← Units.val_mul, mul_inv_cancel,Units.val_one,Matrix.mul_one]
  · rintro ⟨g,hg⟩
    refine ⟨g.1.val,g.2.val,g.1.isUnit,g.2.isUnit,?_⟩
    intro h
    have he := congrArg (fun f : Mark k u=>f h) hg
    change g.2.val*rho h*(g.1⁻¹).val=sigma h at he
    have hm := congrArg (fun m : Rect k u=>m*g.1.val) he
    rw [Matrix.mul_assoc,← Units.val_mul, inv_mul_cancel,Units.val_one,Matrix.mul_one] at hm
    exact hm

theorem orbit_iff_fixed_module_iso (rho sigma : Mark k u)
    (hLr : ∀ w : W k,w≠0 → LineRealized (Set.range rho) w)
    (hLs : ∀ w : W k,w≠0 → LineRealized (Set.range sigma) w) :
    FixedIso rho sigma ↔ ∃ g : LR k u,g • rho=sigma :=
  (fixed_module_iso_iff_marked_equiv rho sigma hLr hLs).trans
    (marked_equiv_iff_native_orbit rho sigma)

/-- Native subgroup preserving the actual action space, in both directions. -/
def SpaceStab (T : Submodule k (Rect k u)) : Subgroup (LR k u) where
  carrier := {g | ∀ h : Rect k u,h∈T ↔ g • h∈T}
  one_mem' := by intro h; rw [one_smul]
  mul_mem' := by
    intro g g' hg hg' h
    rw [mul_smul]
    exact (hg' h).trans (hg (g' • h))
  inv_mem' := by
    intro g hg h
    have he := hg (g⁻¹ • h)
    rw [← mul_smul,mul_inv_cancel,one_smul] at he
    exact he.symm

/-- All markings of one fixed actual space T. Injectivity and exact range
    are part of the type; a marking is not merely a basis-free subspace. -/
abbrev Markings (T : Submodule k (Rect k u)) :=
  {rho : Mark k u // Function.Injective rho ∧ Set.range rho=(T : Set (Rect k u))}

theorem mark_mem_range_iff {T : Submodule k (Rect k u)} (m : Markings T) (h : Rect k u) :
    h ∈ Set.range m.val ↔ h ∈ T :=
  Set.ext_iff.mp m.property.2 h

theorem matrix_action_injective (g : LR k u) :
    Function.Injective (fun m : Rect k u => g • m) := by
  intro x y he
  have h := congrArg (fun m : Rect k u=>g⁻¹ • m) he
  simpa only [← mul_smul,inv_mul_cancel,one_smul] using h

def onMarking (T : Submodule k (Rect k u)) (g : SpaceStab T) (m : Markings T) :
    Markings T := by
  refine ⟨g.val • m.val,?_ ,?_⟩
  · intro a b he
    change g.val • m.val a=g.val • m.val b at he
    exact m.property.1 (matrix_action_injective _ he)
  · ext h
    constructor
    · rintro ⟨a,rfl⟩
      apply (g.property (m.val a)).mp
      exact (mark_mem_range_iff m _).mp ⟨a,rfl⟩
    · intro hh
      let y := g.val⁻¹ • h
      have hy : y∈T := (g.property y).mpr (by simpa [y,← mul_smul] using hh)
      obtain ⟨a,ha⟩ := (mark_mem_range_iff m y).mpr hy
      refine ⟨a,?_⟩
      change g.val • m.val a=h
      rw [ha]
      simp [y,← mul_smul]

instance actionMarkings (T : Submodule k (Rect k u)) :
    MulAction (SpaceStab T) (Markings T) where
  smul := onMarking T
  one_smul m := Subtype.ext (one_smul (LR k u) m.val)
  mul_smul g h m := Subtype.ext (mul_smul g.val h.val m.val)

theorem within_space_orbit (T : Submodule k (Rect k u)) (m n : Markings T) :
    (∃ g : LR k u,g • m.val=n.val) ↔
      ∃ g : SpaceStab T,g • m=n := by
  constructor
  · rintro ⟨g,hg⟩
    have hstab : g∈SpaceStab T := by
      intro h
      constructor
      · intro hh
        obtain ⟨a,rfl⟩ := (mark_mem_range_iff m h).mpr hh
        apply (mark_mem_range_iff n _).mp
        refine ⟨a,?_⟩
        exact (congrArg (fun f : Mark k u=>f a) hg).symm
      · intro hh
        obtain ⟨a,ha⟩ := (mark_mem_range_iff n _).mpr hh
        apply (mark_mem_range_iff m _).mp
        refine ⟨a,?_⟩
        apply matrix_action_injective g
        exact (congrArg (fun f : Mark k u=>f a) hg).trans ha
    exact ⟨⟨g,hstab⟩,Subtype.ext hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨g.val,congrArg Subtype.val hg⟩

theorem marking_iso_iff_stabilizer_orbit (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (m n : Markings T) :
    FixedIso m.val n.val ↔ ∃ g : SpaceStab T,g • m=n := by
  have hm : ∀ w : W k,w≠0 → LineRealized (Set.range m.val) w := by rw [m.property.2]; exact hL
  have hn : ∀ w : W k,w≠0 → LineRealized (Set.range n.val) w := by rw [n.property.2]; exact hL
  exact (orbit_iff_fixed_module_iso m.val n.val hm hn).trans (within_space_orbit T m n)

/-- An actual equivalence between the native marking type and the native
    vector-space isomorphisms H ≃ T. -/
noncomputable def markingEquiv (T : Submodule k (Rect k u)) :
    Markings T ≃ (H k ≃ₗ[k] T) where
  toFun m := LinearEquiv.ofBijective
    (m.val.codRestrict T (fun a=>(mark_mem_range_iff m _).mp ⟨a,rfl⟩))
    ⟨fun a b h=>m.property.1 (congrArg Subtype.val h),
      fun h=>by
        have hh : h.val∈Set.range m.val := by rw [m.property.2]; exact h.property
        obtain ⟨a,ha⟩ := hh
        exact ⟨a,Subtype.ext ha⟩⟩
  invFun e := ⟨T.subtype.comp e.toLinearMap,
    fun a b h=>e.injective (Subtype.ext h),
    by
      ext h
      constructor
      · rintro ⟨a,rfl⟩; exact (e a).property
      · intro hh
        obtain ⟨a,ha⟩ := e.surjective ⟨h,hh⟩
        exact ⟨a,congrArg Subtype.val ha⟩⟩
  left_inv m := by apply Subtype.ext; apply LinearMap.ext; intro a; rfl
  right_inv e := by ext a; rfl

/-- No arbitrary extra pointwise stabilizer is assumed away: native
    compatibility and line coverage + zero common kernel imply a common
    scalar in both blocks. -/
theorem pointwise_stabilizer_scalar (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u)))
    (m : Markings T) (g : SpaceStab T) (hg:g • m=m) :
    ∃ t : k,t≠0 ∧ g.val.1.val=t • 1 ∧ g.val.2.val=t • 1 := by
  have hc : Compatible (T : Set (Rect k u)) g.val.1.val g.val.2.val := by
    intro h hh
    obtain ⟨a,rfl⟩ := (mark_mem_range_iff m h).mpr hh
    have he := congrArg (fun n : Markings T=>n.val a) hg
    change g.val.2.val*m.val a*(g.val.1⁻¹).val=m.val a at he
    have hm := congrArg (fun h : Rect k u=>h*g.val.1.val) he
    rw [Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_one] at hm
    exact hm
  obtain ⟨t,hP,hQ⟩ := compatible_is_same_scalar hL hK _ _ hc
  refine ⟨t,?_,hP,hQ⟩
  intro ht
  have he : g.val.2.val=0 := by simpa [ht] using hQ
  exact g.val.2.ne_zero he

theorem binary_marking_free (T : Submodule (ZMod 2) (Rect (ZMod 2) u))
    (hL : ∀ w : W (ZMod 2),w≠0 → LineRealized (T : Set (Rect (ZMod 2) u)) w)
    (hK : CommonKernelZero (T : Set (Rect (ZMod 2) u)))
    (m : Markings T) (g : SpaceStab T) (hg:g • m=m) : g=1 := by
  obtain ⟨t,ht,hP,hQ⟩ := pointwise_stabilizer_scalar T hL hK m g hg
  have he : t=1 := by
    fin_cases t
    · exact (ht rfl).elim
    · rfl
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    simpa [he] using hP
  · apply Units.ext
    simpa [he] using hQ

#print axioms orbit_iff_fixed_module_iso
#print axioms marking_iso_iff_stabilizer_orbit
#print axioms markingEquiv
#print axioms pointwise_stabilizer_scalar
#print axioms binary_marking_free
end P029.MarkingOrbits
