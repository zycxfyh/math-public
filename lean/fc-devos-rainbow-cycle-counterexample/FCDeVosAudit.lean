import FCDeVosOriginal
open FCDeVos
theorem full_witness :
    (∀ v, ¬ G.Adj v v) ∧
    (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)) ∧
    (¬ ∃ (n : ℕ) (p : Fin (n+3) → Fin 6), Function.Injective p ∧
      (∀ i, G.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i ↦ col (p i) (p (i+1)))) ∧
    (∀ v : Fin 6, ∀ i : Fin 4,
      ¬ Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ col a b=i) v (v-1)) := by
  refine ⟨tournament.1,tournament.2,no_rainbow_cycle,?_⟩
  intro v i h
  exact not_monoReachable_pred v ⟨i,h⟩
example : ¬ OriginalQuestion := refute_original_question
example : HasRainbowCycle G mutantCol := mutant_has_rainbow_cycle

#print axioms tournament
#print axioms uses_every_colour
#print axioms reach_self
#print axioms reach_misses_pred
#print axioms reach_closed
#print axioms reach_mask_sound
#print axioms not_monoReachable_pred
#print axioms no_monosource
#print axioms no_rainbow_three
#print axioms no_rainbow_four
#print axioms no_rainbow_cycle
#print axioms mutant_cycle_edges
#print axioms mutant_cycle_vertices
#print axioms mutant_cycle_colours
#print axioms mutant_has_rainbow_cycle
#print axioms counterexample
#print axioms refute_original_question
#print axioms full_witness
