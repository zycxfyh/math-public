import FCDeVosOriginal

-- A fresh consumer repeats the entire original FC statement with its
-- tournament, rainbow-cycle and arbitrary-walk semantics expanded.
theorem exact_original_fc_negation :
    ¬ (∀ {V C : Type} [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → C),
      ((∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))) →
      (¬ ∃ (n : ℕ) (p : Fin (n + 3) → V), Function.Injective p ∧
        (∀ i, G.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i ↦ c (p i) (p (i+1)))) →
      ∃ v, ∀ w, ∃ i, Relation.ReflTransGen (fun a b ↦ G.Adj a b ∧ c a b = i) v w) :=
  FCDeVos.refute_original_question

open FCDeVos
theorem exact_nontrivial_witness :
    ∃ (T : Digraph (Fin 6)) (c : Fin 6 → Fin 6 → Fin 4),
      ((∀ v, ¬ T.Adj v v) ∧ (∀ u v, u ≠ v → (T.Adj u v ↔ ¬ T.Adj v u))) ∧
      (¬ ∃ (n : ℕ) (p : Fin (n+3) → Fin 6), Function.Injective p ∧
        (∀ i, T.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i ↦ c (p i) (p (i+1)))) ∧
      (∀ i, ∃ a b, T.Adj a b ∧ c a b=i) ∧
      ¬ (∃ v, ∀ w, ∃ i, Relation.ReflTransGen (fun a b ↦ T.Adj a b ∧ c a b=i) v w) :=
  FCDeVos.counterexample

theorem exact_mutant_control :
    Function.Injective (fun i : Fin 4 ↦ mutantCol (mutantCycle i) (mutantCycle (i+1))) :=
  mutant_cycle_colours

#print axioms exact_original_fc_negation
#print axioms exact_nontrivial_witness
#print axioms exact_mutant_control
#print axioms FCDeVos.refute_original_question
#print axioms FCDeVos.counterexample
#print axioms FCDeVos.reach_mask_sound
#print axioms FCDeVos.no_rainbow_cycle
#print axioms FCDeVos.mutant_has_rainbow_cycle
