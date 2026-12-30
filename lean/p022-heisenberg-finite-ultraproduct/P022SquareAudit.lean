/- Candidate controls; no finite group exhaustive search. -/
import P022SquareSentence
import Mathlib.Algebra.Field.ZMod
namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Heisenberg
instance finite_Heisenberg (K : Type*) [Finite K] : Finite (Heisenberg K) :=
  Finite.of_injective (fun x : Heisenberg K => (x.a,x.b,x.c)) (by
    intro x y h
    cases x; cases y
    simpa only [Prod.mk.injEq, Heisenberg.mk.injEq] using h)

/-- True noncommuting pair in H(F3), and its square graph on squares is
exactly identity. It therefore passes totality/functionality/injection
but fails the non-surjectivity clause; dropping that clause is not safe. -/
theorem f3_square_graph_control (z t : Heisenberg (ZMod 3))
    (hz : squareSet (e1 : Heisenberg (ZMod 3)) e2 z)
    (ht : squareSet (e1 : Heisenberg (ZMod 3)) e2 t) :
    sqRel (e1 : Heisenberg (ZMod 3)) e2 z t ↔ z=t := by
  obtain ⟨a,rfl⟩ := squareSet_central _ _ _ hz
  obtain ⟨b,rfl⟩ := squareSet_central _ _ _ ht
  have ha := (std_squareSet a).mp hz
  rw [std_square,central_injective.eq_iff]
  have hsmall : ∀ x : ZMod 3, (∃ y : ZMod 3,y*y=x) → x*x=x := by decide +kernel
  rw [hsmall a ha]

theorem f3_nononto_clause_false :
    ¬ ∃ z : Heisenberg (ZMod 3),squareSet e1 e2 z ∧
      ∀ x, squareSet e1 e2 x → ¬sqRel e1 e2 x z := by
  rintro ⟨z,hz,hn⟩
  exact hn z hz ((f3_square_graph_control z z hz hz).mpr rfl)

theorem f3_sentence_false : ¬Heisenberg (ZMod 3) ⊨ witnessSentence :=
  finite_not_realizes _

#check witnessSentence_realize
#check not_ultraproduct_finite
#print axioms center_coordinates
#print axioms scaled_central_product
#print axioms rational_witness
#print axioms witnessSentence_realize
#print axioms rational_realizes
#print axioms finite_not_realizes
#print axioms not_ultraproduct_finite
#print axioms f3_square_graph_control
#print axioms f3_nononto_clause_false
#print axioms f3_sentence_false
end Heisenberg
end P022

