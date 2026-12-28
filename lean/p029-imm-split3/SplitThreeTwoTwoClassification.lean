/- Actual 2x2 fixed-ring isomorphism classes. Source candidate NOT compiled.
   Reuses the already checked generic GoodMarks, toGoodClasses and native
   orbit quotient bridge from the (3,2) theorem. Cross-class separation by
   conjugate stabilizer cardinality (rank-one and full-rank dual). -/
import SplitThreeHyperplaneExhaustive
import SplitThreeThreeTwoClassification
set_option autoImplicit false
namespace P029.TwoTwoClassification
open P029.NativeCriterion P029.NativeHyperplanes P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.IndependentCount
variable {k : Type*} [Field k] {u : Nat}

/-- A genuine space equivalence conjugates its native stabilizers. -/
def stabTransport (T T' : Submodule k (Rect k u)) (g : LR k u)
    (hg : ∀ x:Rect k u,x∈T↔g • x∈T') : SpaceStab T→SpaceStab T' :=
  fun a=>⟨g*a.val*g⁻¹,by
    intro h
    have hp:=hg (g⁻¹ • h)
    rw [← mul_smul,mul_inv_cancel,one_smul] at hp
    have ha:=a.property (g⁻¹ • h)
    have hafter:=hg (a.val • (g⁻¹ • h))
    rw [mul_smul,mul_smul]
    exact hp.symm.trans (ha.trans hafter)⟩

def stabEquiv (T T' : Submodule k (Rect k u)) (g : LR k u)
    (hg : ∀ x:Rect k u,x∈T↔g • x∈T') : SpaceStab T≃SpaceStab T' where
  toFun:=stabTransport T T' g hg
  invFun:=stabTransport T' T g⁻¹ (fun h=>by
    have he:=hg (g⁻¹ • h)
    rw [← mul_smul,mul_inv_cancel,one_smul] at he
    exact he.symm)
  left_inv :=by
    intro a
    apply Subtype.ext
    change g⁻¹*(g*a.val*g⁻¹)*(g⁻¹)⁻¹=a.val
    group
  right_inv:=by
    intro a
    apply Subtype.ext
    change g*(g⁻¹*a.val*(g⁻¹)⁻¹)*g⁻¹=a.val
    group

abbrev Upper := (upperT : Submodule F (M2 F))
abbrev Trace := (traceT : Submodule F (M2 F))

theorem upper_card : Nat.card (SpaceStab Upper)=4 := by
  rw [upper_stabilizer_card,Nat.card_units]
  norm_num [Nat.card_eq_fintype_card,ZMod.card]

theorem trace_card : Nat.card (SpaceStab Trace)=6 := by
  rw [trace_stabilizer_card,Matrix.card_GL_field,Nat.card_units]
  norm_num [Nat.card_eq_fintype_card,ZMod.card,Fin.prod_univ_succ]

theorem upper_trace_space_disjoint :
    ¬ ∃ g:LR F 2,∀ h:M2 F,h∈Upper ↔ g • h∈Trace := by
  rintro ⟨g,hg⟩
  have h:=Nat.card_congr (stabEquiv Upper Trace g hg)
  rw [upper_card,trace_card] at h
  omega

theorem upper_line (w:W F)(hw:w≠0):LineRealized (↑Upper : Set (M2 F)) w:=
  hyperplane_line_realized Upper upper_dim w hw
theorem upper_kernel : CommonKernelZero (↑Upper:Set (M2 F)) :=
  hyperplane_common_kernel_zero Upper upper_dim
theorem trace_line (w:W F)(hw:w≠0):LineRealized (↑Trace : Set (M2 F)) w:=
  hyperplane_line_realized Trace trace_dim w hw
theorem trace_kernel : CommonKernelZero (↑Trace:Set (M2 F)) :=
  hyperplane_common_kernel_zero Trace trace_dim

def upperClasses := toGoodClasses Upper upper_line upper_kernel
def traceClasses := toGoodClasses Trace trace_line trace_kernel

theorem upper_trace_class_disjoint (a:FixedClasses Upper)(b:FixedClasses Trace):
    upperClasses a≠traceClasses b := by
  induction a using Quotient.inductionOn with | _ m =>
    induction b using Quotient.inductionOn with | _ n =>
      intro h
      have hiso:FixedIso m.val n.val:=Quotient.exact h
      obtain ⟨g,hg⟩:=(orbit_iff_fixed_module_iso _ _
        (toGood Upper upper_line upper_kernel m).property.2.1
        (toGood Trace trace_line trace_kernel n).property.2.1).mp hiso
      exact upper_trace_space_disjoint ⟨g,space_equiv_of_mark_orbit m n g hg⟩

theorem every_two_two_class (m:GoodMarks F 2):
    (∃ a:FixedClasses Upper,upperClasses a=Quotient.mk _ m) ∨
    (∃ b:FixedClasses Trace,traceClasses b=Quotient.mk _ m) := by
  let T:=m.val.range
  have hd:Module.finrank F T=3:=by
    rw [LinearMap.finrank_range_of_inj m.property.1]; simp [H]
  obtain ⟨g,hg⟩ | ⟨g,hg⟩ := all_hyperplane_orbits T hd
  · left
    exact normalized_mark_lift Upper upper_line upper_kernel m g hg
  · right
    exact normalized_mark_lift Trace trace_line trace_kernel m g hg

def combined : (FixedClasses Upper⊕FixedClasses Trace)→GoodClasses F 2 :=
  Sum.elim upperClasses traceClasses

theorem combined_bijective : Function.Bijective combined := by
  constructor
  · intro a b he
    cases a with
    | inl a =>
      cases b with
      | inl b=>exact congrArg Sum.inl (toGoodClasses_inj Upper upper_line upper_kernel he)
      | inr b=>exact (upper_trace_class_disjoint a b he).elim
    | inr a =>
      cases b with
      | inl b=>exact (upper_trace_class_disjoint b a he.symm).elim
      | inr b=>exact congrArg Sum.inr (toGoodClasses_inj Trace trace_line trace_kernel he)
  · intro c
    induction c using Quotient.inductionOn with | _ m =>
      obtain ⟨a,ha⟩ | ⟨b,hb⟩:=every_two_two_class m
      · exact ⟨Sum.inl a,ha⟩
      · exact ⟨Sum.inr b,hb⟩

noncomputable def binary_two_two_classes_equiv :
    (FixedClasses Upper⊕FixedClasses Trace)≃GoodClasses F 2 :=
  Equiv.ofBijective combined combined_bijective

theorem binary_two_two_class_count : Nat.card (GoodClasses F 2)=70 := by
  letI : Finite (Markings Upper):=Finite.of_injective
    (fun m:Markings Upper=>(m.val : H F→M2 F))
    (fun a b h=>Subtype.ext (LinearMap.ext (congrFun h)))
  letI : Finite (Markings Trace):=Finite.of_injective
    (fun m:Markings Trace=>(m.val : H F→M2 F))
    (fun a b h=>Subtype.ext (LinearMap.ext (congrFun h)))
  rw [← Nat.card_congr binary_two_two_classes_equiv,Nat.card_sum,
    upper_binary_class_count,trace_binary_class_count]

#print axioms stabEquiv
#print axioms upper_trace_space_disjoint
#print axioms binary_two_two_classes_equiv
#print axioms binary_two_two_class_count
end P029.TwoTwoClassification
