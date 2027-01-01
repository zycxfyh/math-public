/- Complete an existing family of disjoint actual paths by singleton paths.
   This is a general literal path-cover lemma, not specific to cacti. -/
import FCWOW40Ambient

namespace FCWOW40PathFamily
open SimpleGraph Finset FCWOW40Ambient
open scoped BigOperators
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι]

/-- Complete pairwise disjoint supplied graph paths to a literal path cover.
    The cardinal upper bound is sufficient for the cycle saving argument. -/
theorem complete_disjoint_paths (G : SimpleGraph V) (S : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hp : ∀ i, ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ S i = p.support.toFinset) :
    ∃ P : Finset (Finset V), IsPathCoverLiteral G P ∧
      P.card + (∑ i, (S i).card) ≤ Fintype.card V + Fintype.card ι := by
  classical
  let U : Finset V := (univ : Finset ι).biUnion S
  let L : Finset V := univ \ U
  let F : Finset (Finset V) := (univ : Finset ι).image S
  let J : Finset (Finset V) := L.image (fun z => {z})
  let P := F ∪ J
  have hnone : ∀ x ∈ L, ∀ i, x ∉ S i := by
    intro x hx i hi
    have hnu : x ∉ U := (mem_sdiff.mp hx).2
    exact hnu (mem_biUnion.mpr ⟨i,mem_univ i,hi⟩)
  have hcase : ∀ A ∈ P, (∃ i, A=S i) ∨ (∃ x ∈ L, A={x}) := by
    intro A hA
    rcases mem_union.mp hA with hF|hJ
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hF
      exact Or.inl ⟨i,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hJ
      exact Or.inr ⟨x,hx,rfl⟩
  have hP : IsPathCoverLiteral G P := by
    refine ⟨?_,?_,?_⟩
    · intro A hA B hB hne
      rcases hcase A hA with ⟨i,rfl⟩|⟨x,hx,rfl⟩ <;>
        rcases hcase B hB with ⟨j,rfl⟩|⟨y,hy,rfl⟩
      · exact hd i j (fun he => hne (congrArg S he))
      · apply Finset.disjoint_left.mpr
        intro z hz hz'
        have he := mem_singleton.mp hz'
        subst z
        exact hnone y hy i hz
      · apply Finset.disjoint_left.mpr
        intro z hz hz'
        have he := mem_singleton.mp hz
        subst z
        exact hnone x hx j hz'
      · apply Finset.disjoint_left.mpr
        intro z hz hz'
        have he := mem_singleton.mp hz
        subst z
        have he' := mem_singleton.mp hz'
        subst y
        exact hne rfl
    · intro z _
      by_cases hz : z ∈ U
      · obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
        exact mem_biUnion.mpr ⟨S i,mem_union.mpr (Or.inl (mem_image.mpr ⟨i,hi,rfl⟩)),hzi⟩
      · have hL : z∈L := mem_sdiff.mpr ⟨mem_univ z,hz⟩
        exact mem_biUnion.mpr ⟨{z},mem_union.mpr (Or.inr (mem_image.mpr ⟨z,hL,rfl⟩)),by simp⟩
    · intro A hA
      rcases hcase A hA with ⟨i,rfl⟩|⟨x,_,rfl⟩
      · exact hp i
      · exact ⟨x,x,Walk.nil,Walk.IsPath.mk' (by simp),by simp⟩
  have hU : U.card = ∑ i, (S i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij
    exact hd i j hij
  have hL : L.card+U.card=Fintype.card V := by
    simpa [L] using Finset.card_sdiff_add_card_eq_card
      (show U ⊆ (univ : Finset V) from subset_univ U)
  have hF : F.card ≤ Fintype.card ι := by
    simpa [F] using (Finset.card_image_le (s := (univ : Finset ι)) (f := S))
  have hJ : J.card ≤ L.card := Finset.card_image_le
  have hPu : P.card ≤ F.card+J.card := Finset.card_union_le F J
  exact ⟨P,hP,by omega⟩

end FCWOW40PathFamily
