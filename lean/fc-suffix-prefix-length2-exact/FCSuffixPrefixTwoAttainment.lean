/- Uncompiled. Attainment of the exact discrete length-two profile. -/
import FCSuffixPrefixTwoBounds

namespace FCSuffixPrefixTwo
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem extend_to_card {S T : Finset α} (hST : S ⊆ T) {r : ℕ}
    (hS : S.card ≤ r) (hT : r ≤ T.card) :
    ∃ C : Finset α, S ⊆ C ∧ C ⊆ T ∧ C.card = r := by
  have hc : r-S.card ≤ (T \ S).card := by rw [card_sdiff_of_subset hST]; omega
  obtain ⟨R,hR,hRcard⟩ := exists_subset_card_eq hc
  have hdis : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro p hp hr
    exact (mem_sdiff.mp (hR hr)).2 hp
  refine ⟨S ∪ R,subset_union_left,union_subset hST (fun _ hr => (mem_sdiff.mp (hR hr)).1),?_⟩
  rw [card_union_of_disjoint hdis,hRcard]
  omega

theorem exists_A_with_last (X : Finset α) (a : ℕ)
    (ha : X.card ≤ a) (hqa : a ≤ Fintype.card α * X.card) :
    ∃ A : Finset (α×α), A.card = a ∧ lastSet A = X ∧
      (A ∩ X.product X).card = min a (X.card*X.card) := by
  let I := X.product X
  let D := X.diag
  let Y := (univ : Finset α) \ X
  let O := Y.product X
  have hDI : D ⊆ I := by
    intro p hp
    have H := mem_diag.mp hp
    exact mem_product.mpr ⟨H.1,H.2 ▸ H.1⟩
  have hd : D.card = X.card := diag_card X
  have hi : I.card = X.card*X.card := card_product _ _
  have hI_O : I.card + O.card = Fintype.card α * X.card := by
    have hy : Y.card = Fintype.card α-X.card := card_univ_sdiff _
    have hxq : X.card ≤ Fintype.card α :=
      (card_le_card (subset_univ _)).trans_eq card_univ
    change (X.product X).card + (Y.product X).card = _
    simp only [product_eq_sprod,card_product]
    rw [hy,← Nat.add_mul,Nat.add_sub_of_le hxq]
  let t := min a I.card
  have hDt : D.card ≤ t := le_min (by rw [hd]; exact ha) (card_le_card hDI)
  obtain ⟨C,hDC,hCI,hCt⟩ := extend_to_card hDI hDt (min_le_right _ _)
  have ho : a-t ≤ O.card := by
    by_cases h : a ≤ I.card
    · simp [t,min_eq_left h]
    · have hh : I.card ≤ a := Nat.le_of_lt (lt_of_not_ge h)
      dsimp [t]
      rw [min_eq_right hh]
      omega
  obtain ⟨R,hRO,hRa⟩ := exists_subset_card_eq ho
  have hdis : Disjoint C R := by
    apply Finset.disjoint_left.mpr
    intro p hp hr
    exact (mem_sdiff.mp (mem_product.mp (hRO hr)).1).2
      (mem_product.mp (hCI hp)).1
  let A := C ∪ R
  have hAc : A.card = a := by
    change (C∪R).card = a
    rw [card_union_of_disjoint hdis,hCt,hRa]
    exact Nat.add_sub_of_le (min_le_left _ _)
  have hAX : lastSet A = X := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,hp,hv'⟩ := mem_image.mp hv
      rcases mem_union.mp hp with hp|hp
      · exact hv' ▸ (mem_product.mp (hCI hp)).2
      · exact hv' ▸ (mem_product.mp (hRO hp)).2
    · intro hv
      apply mem_image.mpr
      refine ⟨(v,v),mem_union.mpr (Or.inl (hDC ?_)),rfl⟩
      exact mem_diag.mpr ⟨hv,rfl⟩
  have hAI : A ∩ I = C := by
    ext p
    constructor
    · intro hp
      have hin := (mem_inter.mp hp).2
      rcases mem_union.mp (mem_inter.mp hp).1 with hc|hr
      · exact hc
      · exact False.elim ((mem_sdiff.mp (mem_product.mp (hRO hr)).1).2
          (mem_product.mp hin).1)
    · intro hc
      exact mem_inter.mpr ⟨mem_union.mpr (Or.inl hc),hCI hc⟩
  refine ⟨A,hAc,hAX,?_⟩
  change (A∩I).card = min a (X.card*X.card)
  rw [hAI,hCt]
  simp only [t,hi]

theorem pair_attainment {a x : ℕ} (h : Fits (Fintype.card α) a x) :
    ∃ A B : Finset (α×α), Avoid A B ∧ A.card = a ∧
      (lastSet A).card = x ∧ B.card = capacity (Fintype.card α) a x := by
  obtain ⟨X,hX,hxc⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (show x ≤ (univ : Finset α).card by simpa only [card_univ] using h.1)
  obtain ⟨A,hAc,hAX,hAI⟩ := exists_A_with_last X a
    (hxc.symm ▸ h.2.1) (hxc.symm ▸ h.2.2)
  refine ⟨A,allowable A,avoid_allowable A,hAc,by rw [hAX,hxc],?_⟩
  rw [allowable_card,hAX,hAc,hAI,hxc]
  unfold capacity
  omega

theorem exact_pair_profile {a b : ℕ} :
    (∃ A B : Finset (α×α), Avoid A B ∧ A.card = a ∧ B.card = b) ↔
      ∃ x, Fits (Fintype.card α) a x ∧ b ≤ capacity (Fintype.card α) a x := by
  constructor
  · rintro ⟨A,B,h,hA,hB⟩
    simpa only [hA,hB] using pair_necessary h
  · rintro ⟨x,hfit,hb⟩
    obtain ⟨A,B,h,hA,hx,hB⟩ := pair_attainment hfit
    obtain ⟨B',hB',hc⟩ := exists_subset_card_eq (hB.symm ▸ hb)
    refine ⟨A,B',?_,hA,hc⟩
    exact (avoid_iff_subset _ _).2 (hB'.trans ((avoid_iff_subset _ _).1 h))

end FCSuffixPrefixTwo
