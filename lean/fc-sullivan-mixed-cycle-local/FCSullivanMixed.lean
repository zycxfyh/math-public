/- STATIC CANDIDATE; not yet Lean accepted.
   Local combinatorial obligations for Sullivan's m-free feedback conjecture.
   Does not assert the SCC classification or the full conjecture. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
namespace FCSullivanLocal

variable {W : Type*} [DecidableEq W]

/-- If every out-index is one of the first two successors of every in-index
    on a cycle without period two, there are at most three incident indices.
    The antecedent is precisely the shortest-cycle distance condition,
    not a claim that arbitrary adjacency sets satisfy it. -/
theorem mixed_card_le_three (s : W ≃ W) (hno2 : ∀ i, s (s i) ≠ i)
    (O I : Finset W) (hO : O.Nonempty) (hI : I.Nonempty)
    (h : ∀ i ∈ I, ∀ o ∈ O, o = s i ∨ o = s (s i)) :
    O.card + I.card ≤ 3 := by
  obtain ⟨i,hi⟩ := hI
  obtain ⟨o,ho⟩ := hO
  have hsub (j : W) (hj : j ∈ I) : O ⊆ {s j, s (s j)} := by
    intro x hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h j hj x hx
  have hO2 : O.card ≤ 2 :=
    (Finset.card_le_card (hsub i hi)).trans Finset.card_le_two
  have hIsub : I ⊆ {s.symm o, s.symm (s.symm o)} := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h j hj o ho with he | he
    · left
      simpa using (congrArg s.symm he).symm
    · right
      simpa using (congrArg (fun z => s.symm (s.symm z)) he).symm
  have hI2 : I.card ≤ 2 :=
    (Finset.card_le_card hIsub).trans Finset.card_le_two
  by_contra hb
  have hOc : O.card = 2 := by omega
  have hIc : I.card = 2 := by omega
  have hlt : ({i} : Finset W).card < I.card := by simp [hIc]
  obtain ⟨j,hj,hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hji : j ≠ i := by simpa using hjnot
  have heq : O = {s i, s (s i)} :=
    Finset.eq_of_subset_of_card_le (hsub i hi) (by rw [hOc]; exact Finset.card_le_two)
  have hs1 : s i ∈ O := by rw [heq]; simp
  have hs2 : s (s i) ∈ O := by rw [heq]; simp
  rcases h j hj (s i) hs1 with h1 | h1
  · exact hji (s.injective h1).symm
  · have hij : i = s j := s.injective h1
    rcases h j hj (s (s i)) hs2 with h2 | h2
    · have hsj : s i = j := s.injective h2
      exact hno2 j ((congrArg s hij).symm.trans hsj)
    · exact hji (s.injective (s.injective h2)).symm

theorem mixed_missing_lower [Fintype W]
    (s : W ≃ W) (hno2 : ∀ i, s (s i) ≠ i)
    (O I : Finset W) (hO : O.Nonempty) (hI : I.Nonempty)
    (h : ∀ i ∈ I, ∀ o ∈ O, o = s i ∨ o = s (s i)) :
    Fintype.card W - 3 ≤ ((Finset.univ : Finset W) \ (O ∪ I)).card := by
  have hsum := mixed_card_le_three s hno2 O I hO hI h
  have hu := Finset.card_union_le O I
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  omega

/-- One extra missing incidence is available at each cycle vertex.
    Distinct exterior missing sets are disjoint, so once a mixed
    exterior vertex misses at least L-3, every other misses at most 3. -/
theorem spare_after_mixed (C M N : Finset W)
    (hM : M ⊆ C) (hN : N ⊆ C) (hd : Disjoint M N)
    (hm : C.card - 3 ≤ M.card) : N.card ≤ 3 := by
  have h := Finset.card_le_card (Finset.union_subset hM hN)
  rw [Finset.card_union_of_disjoint hd] at h
  omega

theorem two_large_missing_impossible (C M N : Finset W)
    (hC : 7 ≤ C.card) (hM : M ⊆ C) (hN : N ⊆ C)
    (hm : C.card - 3 ≤ M.card) (hn : C.card - 3 ≤ N.card) :
    ¬ Disjoint M N := by
  intro hd
  have hs := spare_after_mixed C M N hM hN hd hm
  omega

/-- A window of at least four vertices cannot be entirely missing
    from an exterior vertex with at most three non-neighbors on C. -/
theorem window_has_neighbor (S N : Finset W) (hS : 4 ≤ S.card) (hN : N.card ≤ 3) :
    ∃ i, i ∈ S ∧ i ∉ N :=
  Finset.exists_mem_notMem_of_card_lt_card (by omega)

end FCSullivanLocal
