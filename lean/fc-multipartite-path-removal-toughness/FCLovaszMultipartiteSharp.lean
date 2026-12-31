/- Uncompiled follow-on. Symbolic sharp complete multipartite threshold, small types.
   Uses native Sum cardinality; no finite graph enumeration. -/
import FCLovaszMultipartiteUpper
import Mathlib.Data.Fintype.Sum

namespace FCLovaszMultipartite
open Finset SimpleGraph

abbrev ThreePart (k : ℕ) := Fin 2 ⊕ (Fin k ⊕ Fin k)

def labelK (k : ℕ) : ThreePart k → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem outside_labelK_zero (k : ℕ) :
    (outside (labelK k) 0).card = k+k := by
  have he : outside (labelK k) 0 =
      (∅ : Finset (Fin 2)).disjSum ((univ : Finset (Fin k)).disjSum univ) := by
    ext v
    rw [outside,Finset.mem_filter]
    rcases v with a | a
    · simp [labelK]
    · rcases a with a|a <;> simp [labelK]
  rw [he]
  simp

theorem outside_labelK_one (k : ℕ) :
    (outside (labelK k) 1).card = 2+k := by
  have he : outside (labelK k) 1 =
      (univ : Finset (Fin 2)).disjSum ((∅ : Finset (Fin k)).disjSum univ) := by
    ext v
    rw [outside,Finset.mem_filter]
    rcases v with a | a
    · simp [labelK]
    · rcases a with a|a <;> simp [labelK]
  rw [he]
  simp

theorem outside_labelK_two (k : ℕ) :
    (outside (labelK k) 2).card = 2+k := by
  have he : outside (labelK k) 2 =
      (univ : Finset (Fin 2)).disjSum ((univ : Finset (Fin k)).disjSum ∅) := by
    ext v
    rw [outside,Finset.mem_filter]
    rcases v with a | a
    · simp [labelK]
    · rcases a with a|a <;> simp [labelK]
  rw [he]
  simp

theorem labelK_initial (k t : ℕ) (hk : 2 ≤ k) (ht : t ≤ k+2) :
    IsKConnected (partGraph (labelK k)) t := by
  apply (exact_multipartite_connected _ _).mpr
  refine ⟨?_,?_⟩
  · simp [ThreePart]
    omega
  · intro i
    have hi : i=0 ∨ i=1 ∨ i=2 := by
      have hv : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
      rcases hv with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hi with rfl|rfl|rfl
    · rw [outside_labelK_zero]; omega
    · rw [outside_labelK_one]; omega
    · rw [outside_labelK_two]; omega

theorem labelK_cut (k : ℕ) (z : ThreePart k) (hz : labelK k z ≠ 0) :
    ∃ i : Fin 3, labelK k (.inl 0) ≠ i ∧ labelK k (.inl 1) ≠ i ∧
      labelK k z ≠ i ∧ (outside (labelK k) i).card ≤ k+2 := by
  rcases z with a|a
  · exact False.elim (hz rfl)
  · rcases a with a|a
    · refine ⟨2,by simp [labelK],by simp [labelK],by simp [labelK],?_⟩
      rw [outside_labelK_two]; omega
    · refine ⟨1,by simp [labelK],by simp [labelK],by simp [labelK],?_⟩
      rw [outside_labelK_one]; omega

theorem labelK_no_removable_walk (k : ℕ)
    (P : (partGraph (labelK k)).Walk (.inl 0) (.inl 1)) :
    ¬ IsKConnected ((partGraph (labelK k)).induce {v | v ∉ P.support}) k := by
  have H := no_removable_walk (c:=labelK k) (x:=Sum.inl 0) (y:=Sum.inl 1)
    (by intro he; exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj he)) rfl k (labelK_cut k) P
  have he : ((P.support.toFinset : Set (ThreePart k))ᶜ) = {v | v ∉ P.support} := by
    ext v
    simp
  exact fun h => H ((isKConnected_induce_congr (partGraph (labelK k)) k _ _ he).mpr h)

-- Quantification over small finite types is explicit; no general-graph conclusion.
def MultipartiteGood (k t : ℕ) : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [DecidableEq I]
    (c : V → I), IsKConnected (partGraph c) t → ∀ x y : V,
    ∃ P : (partGraph c).Walk x y, P.IsPath ∧ P.toSubgraph.IsInduced ∧
      IsKConnected ((partGraph c).induce {v | v ∉ P.support}) k

theorem multipartite_good_iff (k t : ℕ) (hk : 2 ≤ k) :
    MultipartiteGood k t ↔ k+3 ≤ t := by
  constructor
  · intro h
    by_contra hn
    have ht : t ≤ k+2 := by omega
    obtain ⟨P,_,_,hp⟩ := h (ThreePart k) (Fin 3) (labelK k)
      (labelK_initial k t hk ht) (.inl 0) (.inl 1)
    apply labelK_no_removable_walk k P
    convert hp using 1
  · intro ht
    intro V I _ _ _ c h x y
    apply multipartite_lovasz_upper c k _ x y
    obtain ⟨hn,hout⟩ := (exact_multipartite_connected c t).mp h
    exact (exact_multipartite_connected c (k+3)).mpr
      ⟨lt_of_le_of_lt ht hn,fun i => ht.trans (hout i)⟩

theorem multipartite_threshold_isLeast (k : ℕ) (hk : 2 ≤ k) :
    IsLeast {t : ℕ | MultipartiteGood k t} (k+3) := by
  refine ⟨(multipartite_good_iff k (k+3) hk).mpr le_rfl,?_⟩
  intro t ht
  exact (multipartite_good_iff k t hk).mp ht

end FCLovaszMultipartite
