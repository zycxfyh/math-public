/- Actual native fixed-ring isomorphism classes of represented good markings.
   This is not the unproved assertion about all abstract modules. -/
import SplitThreeThreeTwoDisjoint
import SplitThreeExhaustiveNormalForms
set_option autoImplicit false
namespace P029.ThreeTwoClassification
open P029.NativeCriterion P029.NativeNormalForms P029.SplitRing P029.FixedRingIso
open P029.MarkingOrbits P029.FixedMarkingCount P029.DependentStab P029.DependentCount
open P029.IndependentCount P029.ExhaustiveNormalForms P029.ThreeTwoDisjoint
variable {k : Type*} [Field k] {u : Nat}

abbrev GoodMarks (k : Type*) [Field k] (u : Nat) :=
  {rho : Mark k u // Function.Injective rho ∧
    (∀ w : W k,w≠0 → LineRealized (Set.range rho) w) ∧ CommonKernelZero (Set.range rho)}

def goodSetoid (k : Type*) [Field k] (u : Nat) : Setoid (GoodMarks k u) where
  r m n := FixedIso m.val n.val
  iseqv := ⟨fun m=>⟨LinearEquiv.refl _ _⟩,fun ⟨e⟩=>⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩=>⟨e.trans f⟩⟩

abbrev GoodClasses (k : Type*) [Field k] (u : Nat) := Quotient (goodSetoid k u)

def toGood (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) (m : Markings T) : GoodMarks k u :=
  ⟨m.val,m.property.1,by rw [m.property.2]; exact ⟨hL,hK⟩⟩

def toGoodClasses (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) :
    FixedClasses T → GoodClasses k u :=
  Quotient.map (toGood T hL hK) (fun m n hs=>by
    change FixedIso m.val n.val
    apply (marking_iso_iff_stabilizer_orbit T hL m n).mpr
    obtain ⟨g,hg⟩ := hs
    exact ⟨g⁻¹,by change g⁻¹ • m=n; rw [← hg,← mul_smul,inv_mul_cancel,one_smul]⟩)

theorem toGoodClasses_inj (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) :
    Function.Injective (toGoodClasses T hL hK) := by
  intro a b h
  induction a using Quotient.inductionOn with | _ m =>
    induction b using Quotient.inductionOn with | _ n =>
      apply Quotient.sound
      obtain ⟨g,hg⟩ := (marking_iso_iff_stabilizer_orbit T hL m n).mp (Quotient.exact h)
      exact ⟨g⁻¹,by change g⁻¹ • n=m; rw [← hg,← mul_smul,inv_mul_cancel,one_smul]⟩

theorem space_equiv_of_mark_orbit {T T' : Submodule k (Rect k u)}
    (m : Markings T) (n : Markings T') (g : LR k u) (hg:g • m.val=n.val) :
    ∀ h : Rect k u,h∈T ↔ g • h∈T' := by
  intro h
  constructor
  · intro hh
    obtain ⟨a,rfl⟩ := (mark_mem_range_iff m h).mpr hh
    apply (mark_mem_range_iff n _).mp
    exact ⟨a,(congrArg (fun f : Mark k u=>f a) hg).symm⟩
  · intro hh
    obtain ⟨a,ha⟩ := (mark_mem_range_iff n _).mpr hh
    apply (mark_mem_range_iff m _).mp
    refine ⟨a,matrix_action_injective g ?_⟩
    exact (congrArg (fun f : Mark k u=>f a) hg).trans ha

theorem all_dep_line (w : W F) (_ : w≠0) :
    LineRealized (↑(depT : Submodule F (Rect F 3)) : Set (Rect F 3)) w := by
  change LineRealized (Set.range (P029.ActualCases.dependentRho : Mark F 3)) w
  rw [P029.ActualCases.dependentRho_range]
  exact dependent_realizes_all w

theorem all_dep_kernel : CommonKernelZero (↑(depT : Submodule F (Rect F 3)) : Set (Rect F 3)) := by
  change CommonKernelZero (Set.range (P029.ActualCases.dependentRho : Mark F 3))
  rw [P029.ActualCases.dependentRho_range]
  exact dependent_common_kernel_zero

abbrev BDep := FixedClasses (depT : Submodule F (Rect F 3))
def indClasses := toGoodClasses indT ind_line ind_kernel
def depClasses := toGoodClasses (depT : Submodule F (Rect F 3)) all_dep_line all_dep_kernel

theorem ind_dep_classes_disjoint (a : FixedClasses indT) (b : BDep) :
    indClasses a ≠ depClasses b := by
  induction a using Quotient.inductionOn with | _ m =>
    induction b using Quotient.inductionOn with | _ n =>
      intro h
      have hiso : FixedIso m.val n.val := Quotient.exact h
      obtain ⟨g,hg⟩ := (orbit_iff_fixed_module_iso _ _
        (toGood indT ind_line ind_kernel m).property.2.1
        (toGood depT all_dep_line all_dep_kernel n).property.2.1).mp hiso
      exact indep_dep_disjoint ⟨g,space_equiv_of_mark_orbit m n g hg⟩

theorem normalized_mark_lift (T : Submodule k (Rect k u))
    (hL : ∀ w : W k,w≠0 → LineRealized (T : Set (Rect k u)) w)
    (hK : CommonKernelZero (T : Set (Rect k u))) (m : GoodMarks k u)
    (g : LR k u) (hg : ∀ h : Rect k u,h∈T ↔ g • h∈Set.range m.val) :
    ∃ a : FixedClasses T,toGoodClasses T hL hK a=Quotient.mk _ m := by
  let n : Markings T := ⟨g⁻¹ • m.val,by
    intro a b he
    exact m.property.1 (matrix_action_injective g⁻¹ he),by
    ext h
    constructor
    · rintro ⟨a,rfl⟩
      apply (hg _).mpr
      refine ⟨a,?_⟩
      simp [mark_smul_apply,← mul_smul]
    · intro hh
      obtain ⟨a,ha⟩ := (hg h).mp hh
      refine ⟨a,?_⟩
      rw [mark_smul_apply,ha,← mul_smul,inv_mul_cancel,one_smul]⟩
  refine ⟨Quotient.mk _ n,?_⟩
  apply Quotient.sound
  change FixedIso n.val m.val
  apply (orbit_iff_fixed_module_iso _ _ (toGood T hL hK n).property.2.1 m.property.2.1).mpr
  refine ⟨g,?_⟩
  change g • (g⁻¹ • m.val)=m.val
  simp [← mul_smul]

theorem all_binary_classes (m : GoodMarks F 3) :
    (∃ a : FixedClasses indT,indClasses a=Quotient.mk _ m) ∨
    (∃ b : BDep,depClasses b=Quotient.mk _ m) := by
  let T := m.val.range
  have hd : Module.finrank F T=3 := by
    rw [LinearMap.finrank_range_of_inj m.property.1]
    simp [H]
  obtain ⟨R,hu,he⟩ | ⟨R,hu,he⟩ := exhaustive_normal_forms T hd m.property.2.1 m.property.2.2
  · left
    obtain ⟨r,rfl⟩ := hu
    let g : LR F 3 := (r⁻¹,1)
    have hg (h : Rect F 3) : g • h=h*r.val := by
      change onMatrix g h=_
      simp [onMatrix,g]
    apply normalized_mark_lift indT ind_line ind_kernel m g
    intro h
    change h∈indT ↔ g • h∈T
    rw [hg,he,ind_mem]
    constructor
    · rintro ⟨s,t,v,rfl⟩
      exact ⟨s,t,v,rfl⟩
    · rintro ⟨s,t,v,hq⟩
      exact ⟨s,t,v,matrix_action_injective g (by change g • h = g • _; rw [hg,hg]; exact hq)⟩
  · right
    obtain ⟨r,rfl⟩ := hu
    let g : LR F 3 := (r⁻¹,1)
    have hg (h : Rect F 3) : g • h=h*r.val := by
      change onMatrix g h=_
      simp [onMatrix,g]
    apply normalized_mark_lift depT all_dep_line all_dep_kernel m g
    intro h
    change h∈depT ↔ g • h∈T
    rw [hg,he,dep_mem]
    constructor
    · rintro ⟨s,t,v,rfl⟩
      exact ⟨s,t,v,rfl⟩
    · rintro ⟨s,t,v,hq⟩
      exact ⟨s,t,v,matrix_action_injective g (by change g • h = g • _; rw [hg,hg]; exact hq)⟩

def classMap : (FixedClasses indT ⊕ BDep) → GoodClasses F 3 :=
  Sum.elim indClasses depClasses

theorem classMap_bijective : Function.Bijective classMap := by
  constructor
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (toGoodClasses_inj indT ind_line ind_kernel he)
      | inr b => exact (ind_dep_classes_disjoint a b he).elim
    | inr a =>
      cases b with
      | inl b => exact (ind_dep_classes_disjoint b a he.symm).elim
      | inr b => exact congrArg Sum.inr (toGoodClasses_inj depT all_dep_line all_dep_kernel he)
  · intro c
    induction c using Quotient.inductionOn with | _ m =>
      obtain ⟨a,ha⟩ | ⟨b,hb⟩ := all_binary_classes m
      · exact ⟨Sum.inl a,ha⟩
      · exact ⟨Sum.inr b,hb⟩

noncomputable def binary_three_two_classes_equiv :
    (FixedClasses indT ⊕ BDep) ≃ GoodClasses F 3 :=
  Equiv.ofBijective classMap classMap_bijective

theorem binary_three_two_class_count : Nat.card (GoodClasses F 3)=35 := by
  letI : Finite (Markings indT) := Finite.of_injective
    (fun m : Markings indT=>(m.val : H F → Rect F 3))
    (fun a b h=>Subtype.ext (LinearMap.ext (congrFun h)))
  letI : Finite (Markings (depT : Submodule F (Rect F 3))) := Finite.of_injective
    (fun m : Markings (depT : Submodule F (Rect F 3))=>(m.val : H F → Rect F 3))
    (fun a b h=>Subtype.ext (LinearMap.ext (congrFun h)))
  rw [← Nat.card_congr binary_three_two_classes_equiv,Nat.card_sum,
    independent_binary_class_count,dependent_binary_class_count]

#print axioms binary_three_two_class_count
#print axioms toGoodClasses_inj
#print axioms ind_dep_classes_disjoint
#print axioms all_binary_classes
#print axioms binary_three_two_classes_equiv
end P029.ThreeTwoClassification
