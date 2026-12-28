import WildRamseySparseCore
import Mathlib.Data.Finset.Powerset

namespace WildRamseyPacking
open Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def PairwiseDisjointFamily (F : Finset (Finset X)) : Prop :=
  ∀ A∈F,∀ B∈F,A≠B → Disjoint A B

/-- Only maximality, not a maximum-packing solver, is needed. The proof
    constructs a pairwise disjoint family by inserting nonintersecting
    candidates and records a hit for every omitted nonempty candidate. -/
theorem maximal_pack (P : Finset (Finset X)) (hn : ∀ A∈P,A.Nonempty) :
    ∃ F : Finset (Finset X),F⊆P ∧ PairwiseDisjointFamily F ∧
      ∀ A∈P,∃ B∈F,¬Disjoint A B := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [PairwiseDisjointFamily],by simp⟩
  | @insert a P ha ih =>
    obtain ⟨F,hF,hdis,hcover⟩ := ih (fun A hA=>hn A (Finset.mem_insert_of_mem hA))
    by_cases hit : ∃ B∈F,¬Disjoint a B
    · refine ⟨F,fun A hA=>Finset.mem_insert_of_mem (hF hA),hdis,?_⟩
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl|hA
      · exact hit
      · exact hcover A hA
    · have hnot : a∉F := fun h=>ha (hF h)
      have hdisA (B : Finset X) (hB : B∈F) : Disjoint a B := by
        by_contra h
        exact hit ⟨B,hB,h⟩
      refine ⟨insert a F,?_,?_,?_⟩
      · intro A hA
        rcases Finset.mem_insert.mp hA with rfl|hA
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hF hA)
      · intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with hAe|hAF
        · rcases Finset.mem_insert.mp hB with hBe|hBF
          · exact False.elim (hne (hAe.trans hBe.symm))
          · rw [hAe]; exact hdisA B hBF
        · rcases Finset.mem_insert.mp hB with hBe|hBF
          · rw [hBe]; exact (hdisA A hAF).symm
          · exact hdis A hAF B hBF hne
      · intro A hA
        rcases Finset.mem_insert.mp hA with hAe|hA
        · obtain ⟨x,hx⟩ := hn a (Finset.mem_insert_self _ _)
          refine ⟨a,Finset.mem_insert_self _ _,?_⟩
          intro h
          rw [hAe] at h
          exact (Finset.disjoint_left.mp h) hx hx
        · obtain ⟨B,hB,hh⟩ := hcover A hA
          exact ⟨B,Finset.mem_insert_of_mem hB,hh⟩

/-- If a disjoint family has more members than a forbidden point set, one
    member avoids that point set. Pick an intersection representative
    otherwise; pairwise disjointness makes it an injection. -/
theorem pack_has_disjoint (F : Finset (Finset X)) (B : Finset X)
    (hdis : PairwiseDisjointFamily F) (hlt : B.card<F.card) :
    ∃ A∈F,Disjoint A B := by
  by_contra hn
  push_neg at hn
  have hpoint (A : {A : Finset X // A∈F}) : ∃ x : X,x∈A.val ∧ x∈B := by
    by_contra hh
    apply hn A.val A.property
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hh ⟨x,hxA,hxB⟩
  let p (A : {A : Finset X // A∈F}) : {x : X // x∈B} :=
    ⟨Classical.choose (hpoint A),(Classical.choose_spec (hpoint A)).2⟩
  have hpi : Function.Injective p := by
    intro A C hp
    apply Subtype.ext
    by_contra hne
    have hAC := hdis A.val A.property C.val C.property hne
    have hA := (Classical.choose_spec (hpoint A)).1
    have hC := (Classical.choose_spec (hpoint C)).1
    have hv := congrArg Subtype.val hp
    change Classical.choose (hpoint A)=Classical.choose (hpoint C) at hv
    exact (Finset.disjoint_left.mp hAC) hA (hv.symm ▸ hC)
  have hh := Fintype.card_le_of_injective p hpi
  simp only [Fintype.card_coe] at hh
  omega

theorem pack_union_card_bound (F : Finset (Finset X)) (t : ℕ)
    (hcard : ∀ A∈F,A.card≤t) : (F.biUnion id).card≤F.card*t := by
  calc
    (F.biUnion id).card ≤ ∑ A∈F,A.card := Finset.card_biUnion_le
    _ ≤ ∑ _A∈F,t := Finset.sum_le_sum hcard
    _ = F.card*t := by simp

#print axioms maximal_pack
#print axioms pack_has_disjoint
#print axioms pack_union_card_bound
end
end WildRamseyPacking
