/- Classify the two middle dimension pairs under ordinary fixed-ring
   isomorphism. The normal forms and markings here are the native ones. -/
import FieldOrbitCounts
import FieldMarkTransport
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]

/-- The normal of the trace hyperplane stays invertible under left/right
    change of basis. A linear functional vanishing on the upper space
    has zero first column in the dual coordinates. -/
theorem distinctSpaces :
    ¬ ∃ g : LR k 2, ∀ h : M2 k, h ∈ Tri k ↔ g • h ∈ Tr k := by
  rintro ⟨⟨p,q⟩,hg⟩
  have zero (h : M2 k) (hh : h 1 0 = 0) : traceDual (p⁻¹*q).val h = 0 := by
    have hm := (hg h).mp hh
    change (p,q) • h ∈ (traceT : Submodule k (M2 k)) at hm
    rw [trace_is_dual,LinearMap.mem_ker] at hm
    have ht := dual_transform (1 : M2 k) h p⁻¹ q
    rw [inv_inv,mul_one] at ht
    exact ht.symm.trans hm
  apply unit_col0_ne_zero (p⁻¹*q)
  constructor
  · simpa [traceDual] using zero !![1,0;0,0] rfl
  · simpa [traceDual] using zero !![0,1;0,0] rfl

def triClasses := toGoodClasses (Tri k) triLine triKer
def trClasses := toGoodClasses (Tr k) trLine trKer
def depClasses' := toGoodClasses (Dep k) depLine depKer

theorem distinctClasses (a : FixedClasses (Tri k)) (b : FixedClasses (Tr k)) :
    triClasses a ≠ trClasses b := by
  induction a using Quotient.inductionOn with | _ m =>
    induction b using Quotient.inductionOn with | _ n =>
      intro h
      have hiso : FixedIso m.val n.val := Quotient.exact h
      obtain ⟨g,hg⟩ := (orbit_iff_fixed_module_iso _ _
        (toGood (Tri k) triLine triKer m).property.2.1
        (toGood (Tr k) trLine trKer n).property.2.1).mp hiso
      exact distinctSpaces ⟨g,space_equiv_of_mark_orbit m n g hg⟩

noncomputable def twoClassification (k : Type*) [Field k] :
    (FixedClasses (Tri k) ⊕ FixedClasses (Tr k)) ≃ GoodClasses k 2 := by
  refine Equiv.ofBijective (Sum.elim triClasses trClasses) ⟨?_,?_⟩
  · rintro (a|b) (c|d) h
    · exact congrArg Sum.inl (toGoodClasses_inj (Tri k) triLine triKer h)
    · exact (distinctClasses a d h).elim
    · exact (distinctClasses c b h.symm).elim
    · exact congrArg Sum.inr (toGoodClasses_inj (Tr k) trLine trKer h)
  · intro c
    induction c using Quotient.inductionOn with | _ m =>
      have hd : Module.finrank k m.val.range = 3 := by
        rw [LinearMap.finrank_range_of_inj m.property.1]; simp [H]
      obtain ⟨g,hg⟩ | ⟨g,hg⟩ := all_hyperplane_orbits m.val.range hd
      · obtain ⟨a,ha⟩ := normalized_mark_lift (Tri k) triLine triKer m g hg
        exact ⟨Sum.inl a,ha⟩
      · obtain ⟨b,hb⟩ := normalized_mark_lift (Tr k) trLine trKer m g hg
        exact ⟨Sum.inr b,hb⟩

theorem fourthDirection (hn : Nat.card k ≠ 2) : ∃ a : k, a ≠ 0 ∧ a ≠ 1 := by
  by_contra! h
  apply hn
  refine Nat.card_eq_two_iff.mpr ⟨0,1,zero_ne_one,?_⟩
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
  exact or_iff_not_imp_left.mpr (h x)

/-- An independent normal form realizes only three output lines, even
    when the field has characteristic two. -/
theorem independentOnlyBinary (m : GoodMarks k 3) (r : GL3 k)
    (hr : ∀ h : M23 k, h ∈ m.val.range ↔
      ∃ s t v, h = independentForm s t v * r.val) : Nat.card k = 2 := by
  by_contra hn
  obtain ⟨a,ha,hb⟩ := fourthDirection hn
  have hw : extraLine a ≠ 0 := by
    intro he
    simpa [extraLine] using congrFun he 0
  obtain ⟨X,hX,⟨x,hx⟩,hall⟩ := m.property.2.1 _ hw
  obtain ⟨s,t,v,rfl⟩ := (hr X).mp hX
  apply independent_missing_fourth_line a ha hb
  refine ⟨independentForm s t v,⟨s,t,v,rfl⟩,⟨r.val.mulVec x,?_⟩,?_⟩
  · rw [Matrix.mulVec_mulVec,hx]
  · intro y
    obtain ⟨z,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr r.isUnit y
    rw [Matrix.mulVec_mulVec]
    exact hall z

noncomputable def threeClassification (hn : Nat.card k ≠ 2) :
    FixedClasses (Dep k) ≃ GoodClasses k 3 := by
  refine Equiv.ofBijective depClasses' ⟨toGoodClasses_inj (Dep k) depLine depKer,?_⟩
  intro c
  induction c using Quotient.inductionOn with | _ m =>
    let T := m.val.range
    have hd : Module.finrank k T = 3 := by
      rw [LinearMap.finrank_range_of_inj m.property.1]; simp [H]
    obtain ⟨R,hu,he⟩ | ⟨R,hu,he⟩ := exhaustive_normal_forms T hd m.property.2.1 m.property.2.2
    · obtain ⟨r,rfl⟩ := hu
      exact (hn (independentOnlyBinary m r he)).elim
    · obtain ⟨r,rfl⟩ := hu
      let g : LR k 3 := (r⁻¹,1)
      have hg (h : Rect k 3) : g • h = h*r.val := by
        change onMatrix g h = _
        simp [onMatrix,g]
      apply normalized_mark_lift (Dep k) depLine depKer m g
      intro h
      change h ∈ depT ↔ g • h ∈ T
      rw [hg,he,dep_mem]
      constructor
      · rintro ⟨s,t,v,rfl⟩; exact ⟨s,t,v,rfl⟩
      · rintro ⟨s,t,v,hq⟩
        exact ⟨s,t,v,matrix_action_injective g (by change g • h = g • _; rw [hg,hg]; exact hq)⟩

theorem twoCount [Fintype k] :
    Nat.card (GoodClasses k 2) =
      planeCount (Fintype.card k)*(planeCount (Fintype.card k)-1)
        + (Fintype.card k)^2*((Fintype.card k)^3-1) := by
  let (T : Submodule k (Rect k 2)) : Finite (Markings T) := Finite.of_injective
    (fun m : Markings T => (m.val : H k → Rect k 2))
    (fun a b h => Subtype.ext (LinearMap.ext (congrFun h)))
  rw [← Nat.card_congr (twoClassification k),Nat.card_sum,triCount,trCount]

theorem threeCount [Fintype k] :
    Nat.card (GoodClasses k 3) = planeCount (Fintype.card k) +
      (if Fintype.card k = 2 then 28 else 0) := by
  split
  · rename_i h
    rw [P029.FieldTransport.binaryCount h,h]
    decide
  · rename_i h
    have hn : Nat.card k ≠ 2 := by simpa only [Nat.card_eq_fintype_card] using h
    rw [← Nat.card_congr (threeClassification hn),depCount,add_zero]

#print axioms twoClassification
#print axioms threeClassification
#print axioms independentOnlyBinary
#print axioms twoCount
#print axioms threeCount
end P029.FieldExtension
