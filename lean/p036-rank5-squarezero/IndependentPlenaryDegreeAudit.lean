import RankFivePlenaryBound

namespace IndependentPlenaryDegreeAudit
open RankFivePlenaryDegree RankFivePlenaryBound.Controls

/-- The signed triangular recurrence hypotheses alone cannot force
degree at most three: the actual three-step chain has degree four.
This is not a counterexample involving a monogenic algebra. -/
theorem degree_three_not_uniform : ¬ ((iterate chain 3).2 0).totalDegree ≤ 3 := by
  rw [chain_degree_four]
  omega

#check RankFivePlenaryDegree.iterate_global_bound
#check RankFivePlenaryBridge.flag_plenary_degree
#check RankFivePlenaryBound.rank_five_dim_three_plenary_bound
#print axioms RankFivePlenaryDegree.iterate_global_bound
#print axioms RankFivePlenaryDegree.eval_iterate
#print axioms RankFivePlenaryBridge.flag_basis
#print axioms RankFivePlenaryBridge.flag_plenary_degree
#print axioms RankFivePlenaryBound.rank_five_dim_three_plenary_bound
#print axioms RankFivePlenaryBound.Controls.chain_degree_four
#print axioms degree_three_not_uniform
end IndependentPlenaryDegreeAudit
