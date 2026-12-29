import LovaszOrderedRootNative
namespace LovaszMin.OrderedRoot.Audit
open Classical ExactFiveGrowth
noncomputable section
#check @native_ordered_cover
#check exact_ordered_minimum_classes
#check orderedNativeEquiv
#print axioms exact_ordered_minimum_classes
#print axioms orderedNativeEquiv
#print axioms native_ordered_cover
#print axioms standard_root_action
#print axioms quotient_group_counts
#print axioms classMap_inj
#print axioms classMap_surj

theorem native_id_action (k:Fin 3) (p:P) :
    NativeIso (nativeRep k 1) (nativeRep k p) ↔ Action k p := by
  rw [native_rep_iso_iff,←represented_iso_iff,same_type_iff_coset,
    QuotientGroup.rightRel_apply,inv_one,mul_one,root_mem]

/-- Positive: the two same-pair bowtie roots can be swapped. -/
theorem bowtie_pair_swap : NativeIso (nativeRep 0 1) (nativeRep 0 (Equiv.swap 0 1)) := by
  apply (native_id_action 0 _).mpr
  constructor
  · intro i;fin_cases i <;> decide
  · intro h;contradiction

/-- Positive: the two non-root0 outer vertices of the other triangle
in the aligned split can be swapped. -/
theorem aligned_pair_swap : NativeIso (nativeRep 1 1) (nativeRep 1 (Equiv.swap 2 3)) :=
  (native_id_action 1 _).mpr swap23_action

/-- Negative: a bowtie cross-pair swap alone does not preserve pairing. -/
theorem bowtie_bad_swap : ¬ NativeIso (nativeRep 0 1) (nativeRep 0 (Equiv.swap 1 2)) := by
  intro h
  have e:=((native_id_action 0 _).mp h).1 0
  exact (by decide : ¬ (Equiv.swap 1 2 : P) (stdPair 0)=stdPair ((Equiv.swap 1 2:P) 0)) e

/-- Negative: an aligned swap may not move the unique unextended root. -/
theorem aligned_bad_root : ¬ NativeIso (nativeRep 1 1) (nativeRep 1 (Equiv.swap 0 1)) := by
  intro h
  have e:=(((native_id_action 1 _).mp h).2 (by decide)).1
  exact (by decide : (Equiv.swap 0 1:P) 0≠0) e

/-- Negative: the analogous pair swap in the crossed split violates side. -/
theorem crossed_bad_swap : ¬ NativeIso (nativeRep 2 1) (nativeRep 2 (Equiv.swap 2 3)) := by
  intro h
  have e:=(((native_id_action 2 _).mp h).2 (by decide)).2 2
  exact (by decide : (standard 2).side ((Equiv.swap 2 3:P) 2)≠(standard 2).side 2) e

theorem crossed_trivial_control (p:P) :
    NativeIso (nativeRep 2 1) (nativeRep 2 p) ↔ p=1 := by
  constructor
  · intro h
    exact group2_identity ⟨p,(native_id_action 2 p).mp h⟩
  · intro h;subst p
    exact ⟨⟨Equiv.refl _,by intro a b;exact Iff.rfl⟩,by intro i;change ((nativeRep 2 1).Z i).image id=(nativeRep 2 1).Z i;simp⟩

#print axioms bowtie_pair_swap
#print axioms aligned_pair_swap
#print axioms bowtie_bad_swap
#print axioms aligned_bad_root
#print axioms crossed_bad_swap
#print axioms crossed_trivial_control
end
end LovaszMin.OrderedRoot.Audit
