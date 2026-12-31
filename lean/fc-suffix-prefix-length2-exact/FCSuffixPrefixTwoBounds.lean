/- Uncompiled. Exact finite-alphabet length-two suffix/prefix avoidance bounds.
  The arbitrary-alphabet continuous envelope is prior Zakharov 2602.20143v2. -/
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

namespace FCSuffixPrefixTwo
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def Avoid (A B : Finset (α × α)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a.2 ≠ b.1 ∧ a ≠ b

def lastSet (A : Finset (α × α)) : Finset α := A.image Prod.snd

def allowable (A : Finset (α × α)) : Finset (α × α) :=
  ((univ \ lastSet A).product univ) \ A

def capacity (q a x : ℕ) : ℕ := (q-x)*q - (a-x*x)

def Fits (q a x : ℕ) : Prop := x ≤ q ∧ x ≤ a ∧ a ≤ q*x

theorem last_mem {A : Finset (α×α)} {p : α×α} (hp : p ∈ A) :
    p.2 ∈ lastSet A := mem_image.mpr ⟨p,hp,rfl⟩

theorem avoid_iff_subset (A B : Finset (α×α)) :
    Avoid A B ↔ B ⊆ allowable A := by
  constructor
  · intro h b hb
    apply mem_sdiff.mpr
    constructor
    · apply mem_product.mpr
      refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      intro hi
      obtain ⟨a,ha,he⟩ := mem_image.mp hi
      exact (h a ha b hb).1 he
    · intro ha
      exact (h b ha b hb).2 rfl
  · intro h a ha b hb
    have H := mem_sdiff.mp (h hb)
    have ht := (mem_sdiff.mp (mem_product.mp H.1).1).2
    exact ⟨fun e => ht (e ▸ last_mem ha),fun e => H.2 (e ▸ ha)⟩

theorem avoid_allowable (A : Finset (α×α)) : Avoid A (allowable A) :=
  (avoid_iff_subset _ _).2 (Subset.refl _)

theorem fits_lastSet (A : Finset (α×α)) :
    Fits (Fintype.card α) A.card (lastSet A).card := by
  refine ⟨?_,card_image_le,?_⟩
  · exact (card_le_card (subset_univ _)).trans_eq card_univ
  · have H : A ⊆ (univ : Finset α).product (lastSet A) :=
      fun _ hp => mem_product.mpr ⟨mem_univ _,last_mem hp⟩
    simpa only [product_eq_sprod,card_product,card_univ] using card_le_card H

theorem inter_outside_eq_sdiff (A : Finset (α×α)) :
    A ∩ ((univ \ lastSet A).product univ) =
      A \ ((lastSet A).product (lastSet A)) := by
  ext p
  constructor
  · intro hp
    have ha := (mem_inter.mp hp).1
    have ho := (mem_sdiff.mp (mem_product.mp (mem_inter.mp hp).2).1).2
    exact mem_sdiff.mpr ⟨ha,fun hz => ho (mem_product.mp hz).1⟩
  · intro hp
    have ha := (mem_sdiff.mp hp).1
    have ho : p.1 ∉ lastSet A :=
      fun hz => (mem_sdiff.mp hp).2 (mem_product.mpr ⟨hz,last_mem ha⟩)
    exact mem_inter.mpr ⟨ha,mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ho⟩,mem_univ _⟩⟩

theorem allowable_card (A : Finset (α×α)) :
    (allowable A).card = (Fintype.card α-(lastSet A).card)*Fintype.card α -
      (A.card-(A ∩ ((lastSet A).product (lastSet A))).card) := by
  unfold allowable
  rw [card_sdiff,inter_outside_eq_sdiff,card_sdiff,inter_comm]
  simp only [product_eq_sprod,card_product,card_univ_sdiff,card_univ]

theorem allowable_bound (A : Finset (α×α)) :
    (allowable A).card ≤ capacity (Fintype.card α) A.card (lastSet A).card := by
  have H : (A ∩ ((lastSet A).product (lastSet A))).card ≤
      (lastSet A).card * (lastSet A).card := by
    simpa only [product_eq_sprod,card_product] using
      (card_le_card (show A ∩ ((lastSet A).product (lastSet A)) ⊆
        (lastSet A).product (lastSet A) from inter_subset_right))
  rw [allowable_card]
  unfold capacity
  omega

theorem pair_bound {A B : Finset (α×α)} (h : Avoid A B) :
    B.card ≤ capacity (Fintype.card α) A.card (lastSet A).card :=
  (card_le_card ((avoid_iff_subset _ _).1 h)).trans (allowable_bound A)

theorem pair_necessary {A B : Finset (α×α)} (h : Avoid A B) :
    ∃ x, Fits (Fintype.card α) A.card x ∧
      B.card ≤ capacity (Fintype.card α) A.card x :=
  ⟨(lastSet A).card,fits_lastSet A,pair_bound h⟩

end FCSuffixPrefixTwo
