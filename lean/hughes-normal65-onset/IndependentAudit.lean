import RunGameZ.SharpOnsetFinal

#check RunGameZ.SharpOnset.eventualFirstWin_iff
#check RunGameZ.Normal65Small.fin18_draw
#check RunGameZ.Normal65Small.fin19_win
#check RunGameZ.Normal65Small.fin20_win
#check RunGameZ.SharpOnset.normal_6_5_fin_ge_21

/-- Independent consumer: the statement directly uses the author's NormalWin,
    not an alternative game definition or an unverified evaluator. -/
theorem exact_original_statement (k : ℕ) :
    (∀ n : ℕ, k ≤ n → RunGameZ.NormalWin 6 5 ([] : List (Fin n))) ↔ 19 ≤ k :=
  RunGameZ.SharpOnset.eventualFirstWin_iff k

theorem exact_original_draw18 :
    ¬ RunGameZ.NormalWin 6 5 ([] : List (Fin 18)) ∧
    ¬ RunGameZ.NormalLoss 6 5 ([] : List (Fin 18)) :=
  RunGameZ.Normal65Small.fin18_draw

#print axioms exact_original_statement
#print axioms exact_original_draw18
#print axioms RunGameZ.SharpOnset.eventualFirstWin_iff
#print axioms RunGameZ.SharpOnset.sharp_onset_19
