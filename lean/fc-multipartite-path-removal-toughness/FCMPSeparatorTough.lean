/- Uncompiled. Quantitative edge-removal criterion in complete multipartite graphs.
   Uses the independent generic dominating-edge theorem; does not define infinity. -/
import FCMPSeparator

namespace FCMPSeparator
open Finset SimpleGraph FCLovaszMultipartite FCDominatingToughness
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem multipartite_dominating (c : V → I) (u v : V) (h : c u ≠ c v) :
    Dominating (partGraph c) u v := by
  intro w
  by_cases he : c w = c u
  · exact Or.inr (fun q => h (he.symm.trans q))
  · exact Or.inl he

theorem separator_bound_iff (c : V → I) (u v : V) (h : c u ≠ c v) (t : ℝ) :
    (∀ (S : Set V) (hu : u ∉ S) (hv : v ∉ S),
        ¬ ((eraseEdge (partGraph c) u v).induce Sᶜ).Reachable ⟨u,hu⟩ ⟨v,hv⟩ →
        t * 2 ≤ S.ncard) ↔
      t * 2 ≤ min ((cutU c u v).card : ℝ) ((cutU c v u).card : ℝ) := by
  constructor
  · intro hb
    have hU := cutU_retains c u v
    have hV := cutU_retains c v u
    have hu := hb (cutU c u v : Set V) hU.1 hU.2
      ((exact_separator c u v h _ hU.1 hU.2).mpr (Or.inl (fun _ hx => hx)))
    have hv := hb (cutU c v u : Set V) hV.2 hV.1
      ((exact_separator c u v h _ hV.2 hV.1).mpr (Or.inr (fun _ hx => hx)))
    rw [Set.ncard_coe_finset] at hu hv
    exact le_min hu hv
  · intro hb S hu hv hs
    rcases (exact_separator c u v h S hu hv).mp hs with hU|hV
    · have hC := Set.ncard_le_ncard hU
      rw [Set.ncard_coe_finset] at hC
      exact (hb.trans (min_le_left _ _)).trans (Nat.cast_le.mpr hC)
    · have hC := Set.ncard_le_ncard hV
      rw [Set.ncard_coe_finset] at hC
      exact (hb.trans (min_le_right _ _)).trans (Nat.cast_le.mpr hC)

theorem multipartite_tough_erase_iff (c : V → I) (u v : V)
    (h : c u ≠ c v) (t : ℝ) :
    IsTough (eraseEdge (partGraph c) u v) t ↔ IsTough (partGraph c) t ∧
      t * 2 ≤ min
        (((outside c (c u)).card - 1 : ℕ) : ℝ)
        (((outside c (c v)).card - 1 : ℕ) : ℝ) := by
  rw [tough_erase_dominating_iff (partGraph c) u v h (multipartite_dominating c u v h),
      separator_bound_iff c u v h t, cutU_card c u v h, cutU_card c v u h.symm]

end FCMPSeparator
