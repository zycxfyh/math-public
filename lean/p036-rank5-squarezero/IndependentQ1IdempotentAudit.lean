import RankFiveQ1IdempotentDegree
import RankFiveQ1IdempotentLower

noncomputable section
namespace IndependentQ1IdempotentAudit
open RankFiveQ1IdempotentDegree RankFiveQ1IdempotentWords
open RankFiveQ1IdempotentWitness RankFiveQ1IdempotentLower
open RankFiveQ1AmbientDegree RankFivePlenaryDegree MvPolynomial
open scoped BigOperators

theorem witness_cubic :
    ∃b:Module.Basis (Fin (Module.finrank ℚ Sflat)) ℚ Sflat,
    ∃f:ℕ→P ℚ 1 (Module.finrank ℚ Sflat),
    ∃g:ℕ→Fin (Module.finrank ℚ Sflat)→P ℚ 1 (Module.finrank ℚ Sflat),
      (∀k,(f k).totalDegree≤3 ∧ ∀i,(g k i).totalDegree≤3) ∧
      ∀u:ℚ,∀w:Sflat,∀k,
        let η:Fin 1 ⊕ Fin (Module.finrank ℚ Sflat)→ℚ:=Sum.elim (fun _=>u) (b.equivFun w)
        ambientPlenary m (E+u • N+w.1) k =
          E+eval η (f k) • N+∑i,eval η (g k i) • (b i).1 :=
  ambient_degree_three_idempotent_any_field m wt E N Sflat witness_conditions
    (by norm_num) (by norm_num) ⟨p,idempotent.1,idempotent.2⟩

theorem witness_no_quadratic :
    ¬(∃b:Module.Basis (Fin (Module.finrank ℚ Sflat)) ℚ Sflat,
    ∃f:ℕ→P ℚ 1 (Module.finrank ℚ Sflat),
    ∃g:ℕ→Fin (Module.finrank ℚ Sflat)→P ℚ 1 (Module.finrank ℚ Sflat),
      (∀k,(f k).totalDegree≤2 ∧ ∀i,(g k i).totalDegree≤2) ∧
      ∀u:ℚ,∀w:Sflat,∀k,
        let η:Fin 1 ⊕ Fin (Module.finrank ℚ Sflat)→ℚ:=Sum.elim (fun _=>u) (b.equivFun w)
        ambientPlenary m (E+u • N+w.1) k =
          E+eval η (f k) • N+∑i,eval η (g k i) • (b i).1):=by
  rintro ⟨B,f,g,hd,he⟩
  exact no_quadratic_any_basis B (f 2) (g 2) (hd 2).2 (fun u w=>he u w 2)

#check @ambient_degree_three_idempotent_any_field
#print axioms ambient_degree_three_idempotent_any_field
#print axioms original_three_words_idempotent_any_field
#print axioms RankFiveQ1IdempotentRepeated.normalized_repeated_three_idempotent
#print axioms RankFiveQ1IdempotentDistinct.normalized_distinct_three_idempotent
#print axioms RankFiveQ1IdempotentD0.sharp_three_words
#print axioms RankFiveQ1IdempotentDistinctOriented.oriented
#print axioms idempotent
#print axioms witness_conditions
#print axioms exact_rank_five
#print axioms witness_cubic
#print axioms witness_no_quadratic
end IndependentQ1IdempotentAudit