/- UNCOMPILED OPL168: width-two order compression, not the planar drawing bridge. -/
import OPL168IntegerScale
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace OPL168
open Finset

def SignEq (a b : ℚ) : Prop :=
  (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)

theorem signEq_mul (c a b : ℚ) (h : SignEq a b) : SignEq (c*a) (c*b) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb := h.1.mp ha
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have h1 := mul_pos_of_neg_of_neg hc ha
      have h2 := mul_pos_of_neg_of_neg hc hb
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h0 <;> linarith
    · simp [SignEq,hc]
    · have h1 := mul_neg_of_pos_of_neg hc ha
      have h2 := mul_neg_of_pos_of_neg hc hb
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h0 <;> linarith
  · have hb := h.2.1.mp ha
    simp [SignEq,ha,hb]
  · have hb := h.2.2.mp ha
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have h1 := mul_neg_of_neg_of_pos hc ha
      have h2 := mul_neg_of_neg_of_pos hc hb
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h0 <;> linarith
    · simp [SignEq,hc]
    · have h1 := mul_pos hc ha
      have h2 := mul_pos hc hb
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro h0 <;> linarith

-- If two columns suffice, a triple always has a same-column pair.
theorem orient_two_columns (x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℚ)
    (hx : x1=x2 ∨ x1=x3 ∨ x2=x3)
    (h12 : SignEq (y2-y1) (z2-z1))
    (h13 : SignEq (y3-y1) (z3-z1))
    (h23 : SignEq (y3-y2) (z3-z2)) :
    SignEq (orient (x1,y1) (x2,y2) (x3,y3))
      (orient (x1,z1) (x2,z2) (x3,z3)) := by
  rcases hx with h|h|h
  · subst x2
    have e (a b c : ℚ) : orient (x1,a) (x1,b) (x3,c) = (x1-x3)*(b-a) := by
      simp [orient] <;> ring
    simp only [e]
    exact signEq_mul _ _ _ h12
  · subst x3
    have e (a b c : ℚ) : orient (x1,a) (x2,b) (x1,c) = (x2-x1)*(c-a) := by
      simp [orient]
    simp only [e]
    exact signEq_mul _ _ _ h13
  · subst x3
    have e (a b c : ℚ) : orient (x1,a) (x2,b) (x2,c) = (x2-x1)*(c-b) := by
      simp [orient] <;> ring
    simp only [e]
    exact signEq_mul _ _ _ h23

noncomputable def heightRank {n : ℕ} (y : Fin n → ℚ) (i : Fin n) : ℕ :=
  ((univ.image y).filter fun t => t < y i).card

theorem heightRank_lt {n : ℕ} (y : Fin n → ℚ) (i : Fin n) :
    heightRank y i < n := by
  classical
  have hs : (univ.image y).filter (fun t => t < y i) ⊂ univ.image y := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro he
    have hm : y i ∈ univ.image y := mem_image.mpr ⟨i,mem_univ i,rfl⟩
    rw [← he] at hm
    exact (lt_irrefl _ (mem_filter.mp hm).2)
  exact lt_of_lt_of_le (card_lt_card hs) (by simpa using (card_image_le (s:=univ) (f:=y)))

theorem heightRank_lt_iff {n : ℕ} (y : Fin n → ℚ) (i j : Fin n) :
    heightRank y i < heightRank y j ↔ y i < y j := by
  classical
  have strict (a b : Fin n) (h : y a < y b) : heightRank y a < heightRank y b := by
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,lt_trans (mem_filter.mp ht).2 h⟩,?_⟩
    intro he
    have hm : y a ∈ (univ.image y).filter (fun t => t < y b) :=
      mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ a,rfl⟩,h⟩
    rw [← he] at hm
    exact lt_irrefl _ (mem_filter.mp hm).2
  constructor
  · intro h
    by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with he|he
    · have e : heightRank y i = heightRank y j := by simp [heightRank,he]
      omega
    · have h' := strict j i he
      omega
  · exact strict i j

theorem heightRank_sign {n : ℕ} (y : Fin n → ℚ) (i j : Fin n) :
    SignEq (y j-y i) ((heightRank y j:ℚ)-(heightRank y i:ℚ)) := by
  have h1 := heightRank_lt_iff y i j
  have h2 := heightRank_lt_iff y j i
  have he : heightRank y i = heightRank y j ↔ y i = y j := by
    constructor
    · intro h
      rcases lt_trichotomy (y i) (y j) with hl|he|hr
      · have := h1.mpr hl
        omega
      · exact he
      · have := h2.mpr hr
        omega
    · intro h
      simp [heightRank,h]
  have ha : ((heightRank y j:ℚ) < (heightRank y i:ℚ)) ↔ y j < y i := by exact_mod_cast h2
  have hb : ((heightRank y j:ℚ) = (heightRank y i:ℚ)) ↔ y j = y i := by
    have h' : heightRank y j = heightRank y i ↔ y j = y i := by simpa [eq_comm] using he
    exact_mod_cast h'
  have hc : ((heightRank y i:ℚ) < (heightRank y j:ℚ)) ↔ y i < y j := by exact_mod_cast h1
  unfold SignEq
  simp only [sub_neg,sub_eq_zero,sub_pos]
  exact ⟨ha.symm,hb.symm,hc.symm⟩

-- The original x-coordinates are unchanged. All vertical ranks are in [0,n).
-- This proves sign preservation, not native tree-drawing semantics.
theorem width_two_rank_compression {n : ℕ} (x y : Fin n → ℚ) (u v : ℚ)
    (hx : ∀ i, x i = u ∨ x i = v) :
    ∃ z : Fin n → ℕ, (∀ i, z i < n) ∧
      (∀ i j, SignEq (y j-y i) ((z j:ℚ)-(z i:ℚ))) ∧
      (∀ i j k, SignEq (orient (x i,y i) (x j,y j) (x k,y k))
        (orient (x i,z i) (x j,z j) (x k,z k))) := by
  refine ⟨heightRank y,heightRank_lt y,heightRank_sign y,?_⟩
  intro i j k
  have he : x i=x j ∨ x i=x k ∨ x j=x k := by
    rcases hx i with hi|hi <;> rcases hx j with hj|hj <;> rcases hx k with hk|hk
    all_goals first
      | exact Or.inl (hi.trans hj.symm)
      | exact Or.inr (Or.inl (hi.trans hk.symm))
      | exact Or.inr (Or.inr (hj.trans hk.symm))
  exact orient_two_columns _ _ _ _ _ _ _ _ _ he
    (heightRank_sign y i j) (heightRank_sign y i k) (heightRank_sign y j k)

end OPL168
