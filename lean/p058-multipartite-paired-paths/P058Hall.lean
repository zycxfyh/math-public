import Mathlib.Combinatorics.Hall.Finite

namespace P058

/-- Finite connector matching; no graph assumptions, no restriction on unused colors. -/
theorem avoid_same_color_matching {I V C : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq V] [DecidableEq C]
    (d : I → C) (c : V → C) (U : Finset V)
    (hTotal : Fintype.card I ≤ U.card)
    (hPer : ∀ k, (Finset.univ.filter (fun i => d i = k)).card ≤
      (U.filter (fun v => c v ≠ k)).card) :
    ∃ f : I → V, Function.Injective f ∧
      ∀ i, f i ∈ U ∧ c (f i) ≠ d i := by
  classical
  let t : I → Finset V := fun i => U.filter (fun v => c v ≠ d i)
  have hh : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      by_cases hm : ∀ j ∈ s, d j = d i
      · have hs' : s ⊆ Finset.univ.filter (fun j => d j = d i) := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm j hj⟩
        have ht' : t i ⊆ s.biUnion t := by
          intro v hv
          exact Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
        exact (Finset.card_le_card hs').trans
          ((hPer (d i)).trans (Finset.card_le_card ht'))
      · push_neg at hm
        obtain ⟨j, hj, hji⟩ := hm
        have hU : U ⊆ s.biUnion t := by
          intro v hv
          by_cases hc : c v = d i
          · exact Finset.mem_biUnion.mpr ⟨j, hj,
              Finset.mem_filter.mpr ⟨hv, by simpa [hc] using Ne.symm hji⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨i, hi,
              Finset.mem_filter.mpr ⟨hv, hc⟩⟩
        exact (Finset.card_le_univ s).trans
          (hTotal.trans (Finset.card_le_card hU))
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [he]
  obtain ⟨f, hf, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
  exact ⟨f, hf, fun i => Finset.mem_filter.mp (hmem i)⟩

end P058
