import FCDeVosSinkChain
open FCDeVos
open FCDeVos.SinkChain

-- A direct consumer of the arbitrary-order witness, including k=0.
example : Fintype.card (W 0) = 6 := card_witness 0
example : Fintype.card (W 1) = 7 := card_witness 1
example : (joinG 1).Adj (.inl 0) (.inr 0) := trivial
example : ¬ (joinG 1).Adj (.inr 0) (.inl 0) := id
example : ¬ MonoReachable (joinG 1) joinCol (.inr 0) (.inl 0) :=
  new_cannot_reach_old 0 0
example : ¬ HasRainbowCycle (joinG 1) joinCol := join_no_cycle 1

theorem all_orders_witness (n : ℕ) (hn : 6 ≤ n) :
    Fintype.card (W (n-6)) = n ∧
    ∃ (T : Digraph (W (n-6))) (c : W (n-6) → W (n-6) → Fin 4),
      ((∀ v, ¬ T.Adj v v) ∧
        (∀ u v, u ≠ v → (T.Adj u v ↔ ¬ T.Adj v u))) ∧
      (¬ ∃ (m : ℕ) (p : Fin (m+3) → W (n-6)), Function.Injective p ∧
        (∀ i, T.Adj (p i) (p (i+1))) ∧
        Function.Injective (fun i => c (p i) (p (i+1)))) ∧
      (∀ i, ∃ a b, T.Adj a b ∧ c a b=i) ∧
      ¬ (∃ v, ∀ w, ∃ i, Relation.ReflTransGen (fun a b => T.Adj a b ∧ c a b=i) v w) :=
  counterexample_at_order n hn

#print axioms join_tournament
#print axioms join_all_colours
#print axioms rank_strict_from_new
#print axioms cycle_rank_zero
#print axioms old_of_rank_zero
#print axioms join_no_cycle
#print axioms oldMask_closed
#print axioms old_mask_sound
#print axioms old_cannot_reach_pred
#print axioms new_closed
#print axioms new_mask_sound
#print axioms new_cannot_reach_old
#print axioms join_no_monosource
#print axioms card_witness
#print axioms extension
#print axioms counterexample_at_order
#print axioms all_orders_witness
