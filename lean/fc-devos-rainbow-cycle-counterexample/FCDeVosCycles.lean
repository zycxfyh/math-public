import FCDeVosDefinitions

namespace FCDeVos

-- A rainbow cycle has at most four arcs because its edge-colour map is injective.
-- The finite checks do not even require injectivity of the vertex sequence,
-- so these also exclude rainbow closed walks of the respective lengths.
theorem no_rainbow_three :
    ¬ ∃ p : Fin 3 → V, (∀ i, G.Adj (p i) (p (i+1))) ∧
      Function.Injective (fun i ↦ col (p i) (p (i+1))) := by
  unfold Function.Injective col
  decide +kernel

theorem no_rainbow_four :
    ¬ ∃ p : Fin 4 → V, (∀ i, G.Adj (p i) (p (i+1))) ∧
      Function.Injective (fun i ↦ col (p i) (p (i+1))) := by
  unfold Function.Injective col
  decide +kernel

theorem no_rainbow_cycle : ¬ HasRainbowCycle G col := by
  rintro ⟨n,p,_,ha,hc⟩
  have hn : n+3 ≤ 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hc
  have h : n=0 ∨ n=1 := by omega
  rcases h with rfl | rfl
  · exact no_rainbow_three ⟨p,ha,hc⟩
  · exact no_rainbow_four ⟨p,ha,hc⟩

theorem mutant_cycle_edges : ∀ i : Fin 4, G.Adj (mutantCycle i) (mutantCycle (i+1)) := by
  decide +kernel
theorem mutant_cycle_vertices : Function.Injective mutantCycle := by
  unfold Function.Injective
  decide +kernel
theorem mutant_cycle_colours :
    Function.Injective (fun i : Fin 4 ↦ mutantCol (mutantCycle i) (mutantCycle (i+1))) := by
  unfold Function.Injective mutantCol col
  decide +kernel

theorem mutant_has_rainbow_cycle : HasRainbowCycle G mutantCol :=
  ⟨1,mutantCycle,mutant_cycle_vertices,mutant_cycle_edges,mutant_cycle_colours⟩

end FCDeVos
