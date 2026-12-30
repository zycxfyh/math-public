import P058BalancedCapacity
import P058BipartiteCapacity
open P058
#check P058.balanced_cutoff
#check P058.bipartite_balanced_cutoff
#check P058.bipartite_cross_sufficient
#check P058.extend_pairs
#check P058.bipair_balanced
#check P058.bipair_same_count

theorem all222_two : ∀ e : Fin 2 × Bool ↪ Fin 3 × Fin 2, Cover Prod.fst e :=
  (balanced_cutoff 3 2 2 (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

theorem not_all222_three : ∃ e : Fin 3 × Bool ↪ Fin 3 × Fin 2, ¬ Cover Prod.fst e :=
  balanced_counterexample 3 2 3 (by decide) (by decide) (by decide)

theorem odd_part_other_pairs : ∃ e : Fin 4 × Bool ↪ Fin 3 × Fin 3, ¬ Cover Prod.fst e :=
  balanced_counterexample 3 3 4 (by decide) (by decide) (by decide)

theorem bip3_balanced_two : ∀ e : Fin 2 × Bool ↪ Bool × Fin 3, BalancedEnds e → Cover Prod.fst e :=
  (bipartite_balanced_cutoff 3 2 (by decide) (by decide)).mpr (by decide)

theorem bip3_balanced_three_fail : ∃ e : Fin 3 × Bool ↪ Bool × Fin 3,
    BalancedEnds e ∧ ¬ Cover Prod.fst e :=
  bipartite_balanced_counterexample 3 3 (by decide) (by decide)

theorem bip4_odd_balanced_three : ∀ e : Fin 3 × Bool ↪ Bool × Fin 4, BalancedEnds e → Cover Prod.fst e :=
  (bipartite_balanced_cutoff 4 3 (by decide) (by decide)).mpr (by decide)

theorem bip3_cross_three : ∀ e : Fin 3 × Bool ↪ Bool × Fin 3,
    (∀ i, (start e i).1 ≠ (finish e i).1) → Cover Prod.fst e :=
  bipartite_cross_sufficient 3 3 (by decide)

#print axioms P058.cover_iff
#print axioms P058.balanced_sufficient
#print axioms P058.canonical_pairs
#print axioms P058.extend_pairs
#print axioms P058.balanced_counterexample
#print axioms P058.balanced_cutoff
#print axioms P058.endpointCount_eq_ends_color
#print axioms P058.twice_demand_color_le_ends
#print axioms P058.bipair_balanced
#print axioms P058.bipair_same_count
#print axioms P058.bipartite_balanced_counterexample
#print axioms P058.bipartite_balanced_cutoff
#print axioms P058.bipartite_cross_sufficient
#print axioms all222_two
#print axioms not_all222_three
#print axioms odd_part_other_pairs
#print axioms bip3_balanced_two
#print axioms bip3_balanced_three_fail
#print axioms bip4_odd_balanced_three
#print axioms bip3_cross_three
