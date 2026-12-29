import IndependentSharpFourAudit
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace RankFiveSharpFourOriginalLower
open RankFiveSharpFourWitness RankFiveSharpFourDegree IndependentSharpFourAudit
open RankFivePlenaryDegree MvPolynomial

/-- Over Q, the quartic is not a nonunique representation of the
same finite-field function. No polynomial of smaller degree can
represent this actual output coordinate on all weight-one inputs. -/
theorem literal_minimum_degree (q:R)
    (h:∀u:Fin 1→ℚ,∀w:Fin 6→ℚ,
      eval (Sum.elim u w) q=(literal^[3] (encode u w)) 7) :
    q.totalDegree=4 := by
  have he:q=(iterate recurrence 3).2 0:=by
    apply MvPolynomial.funext
    intro a
    let u:Fin 1→ℚ:=fun i=>a (Sum.inl i)
    let w:Fin 6→ℚ:=fun i=>a (Sum.inr i)
    have ha:Sum.elim u w=a:=by funext i; cases i <;> rfl
    rw [←ha,h u w,(literal_degree_four.2 u w)]
  rw [he,exact_degree_four]

theorem no_cubic_literal :
    ¬∃q:R,q.totalDegree≤3 ∧
      ∀u:Fin 1→ℚ,∀w:Fin 6→ℚ,
        eval (Sum.elim u w) q=(literal^[3] (encode u w)) 7 := by
  rintro ⟨q,hq,h⟩
  rw [literal_minimum_degree q h] at hq
  omega

#print axioms literal_minimum_degree
#print axioms no_cubic_literal
end RankFiveSharpFourOriginalLower
