import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

open scoped BigOperators
namespace IARCover1943

variable {V : Type} [Fintype V] [DecidableEq V]

theorem summand_le (f : V → Nat) (x : V) :
    f x ≤ ∑ y, f y :=
  Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ x)

theorem pair_le (f : V → Nat) {x y : V} (h : x ≠ y) :
    f x + f y ≤ ∑ z, f z := by
  have hsub : ({x,y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  simpa only [Finset.sum_pair h] using
    (Finset.sum_le_sum_of_subset (f := f) hsub)

theorem triple_le (f : V → Nat) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f x + f y + f z ≤ ∑ t, f t := by
  have hsub : ({x,y,z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hx : x ∉ ({y,z} : Finset V) := by simp [hxy,hxz]
  have hh := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_insert hx, Finset.sum_pair hyz] at hh
  omega

/-- Every nonzero symmetric excess table of total vertex budget two
    with row sum three times vertex excess is concentrated on one edge.
    This is an abstract arithmetic layer, not yet the block-intake bridge. -/
theorem unique_excess_pair
    (e : V → Nat) (g : V → V → Nat)
    (ht : ∑ x, e x = 2)
    (hs : ∀ x y, g x y = g y x)
    (hd : ∀ x, g x x = 0)
    (hr : ∀ x, ∑ y, g x y = 3 * e x) :
    ∃ a b : V, a ≠ b ∧ e a = 1 ∧ e b = 1 ∧
      (∀ x, x ≠ a → x ≠ b → e x = 0) ∧ g a b = 3 ∧
      (∀ x y, ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → g x y = 0) := by
  classical
  have he : ∃ a, 0 < e a := by
    by_contra hn
    have hz : ∀ a, e a = 0 := by
      intro a
      by_contra h
      exact hn ⟨a, Nat.pos_of_ne_zero h⟩
    simpa [hz] using ht
  obtain ⟨a,ha⟩ := he
  have he' : ∃ b, 0 < g a b := by
    by_contra hn
    have hz : ∀ b, g a b = 0 := by
      intro b
      by_contra h
      exact hn ⟨b, Nat.pos_of_ne_zero h⟩
    have hzero := hr a
    simp [hz] at hzero
    omega
  obtain ⟨b,hab⟩ := he'
  have hn : a ≠ b := by
    intro h
    subst b
    simp [hd] at hab
  have hba := summand_le (g b) a
  rw [← hs a b,hr b] at hba
  have hb : 0 < e b := by omega
  have hp := pair_le e hn
  rw [ht] at hp
  have ha1 : e a = 1 := by omega
  have hb1 : e b = 1 := by omega
  have hz : ∀ x, x ≠ a → x ≠ b → e x = 0 := by
    intro x hxa hxb
    have h3 := triple_le e hn hxa.symm hxb.symm
    rw [ht,ha1,hb1] at h3
    omega
  have hrow0 : ∀ x, e x = 0 → ∀ y, g x y = 0 := by
    intro x hx y
    have hle := summand_le (g x) y
    rw [hr x,hx] at hle
    omega
  have hgab : g a b = 3 := by
    have hsum : (∑ y, g a y) = g a b := by
      apply Finset.sum_eq_single_of_mem b (Finset.mem_univ b)
      intro y _ hy
      by_cases hya : y = a
      · subst y
        exact hd a
      · rw [hs a y]
        exact hrow0 y (hz y hya hy) a
    have h := hr a
    rw [hsum,ha1] at h
    omega
  refine ⟨a,b,hn,ha1,hb1,hz,hgab,?_⟩
  intro x y h
  by_cases hxa : x = a
  · subst x
    by_cases hyb : y = b
    · exact False.elim (h (Or.inl ⟨rfl,hyb⟩))
    · by_cases hya : y = a
      · subst y
        exact hd a
      · rw [hs a y]
        exact hrow0 y (hz y hya hyb) a
  · by_cases hxb : x = b
    · subst x
      by_cases hya : y = a
      · exact False.elim (h (Or.inr ⟨rfl,hya⟩))
      · by_cases hyb : y = b
        · subst y
          exact hd b
        · rw [hs b y]
          exact hrow0 y (hz y hya hyb) b
    · exact hrow0 x (hz x hxa hxb) y

end IARCover1943
