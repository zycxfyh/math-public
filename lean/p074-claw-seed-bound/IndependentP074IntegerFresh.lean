import P074IntegerAudit
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
example {V : Type*} [Fintype V] (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v) (h55 : 55≤Fintype.card V) :
    ∃ A,ExactOrientation G Finset.univ A ∧ IntegerNZ3On A :=
  order_ge55_integer_nz3 G hc h2 hδ h55
example {V : Type*} [Fintype V] (G : SimpleGraph V) (A : V→V→Prop)
    (hA : ExactOrientation G Finset.univ A) :
    IntegerNZ3On A ↔ ∃ f : Assignment V,Skew f ∧ SupportedOn G Finset.univ f ∧
      ∀ v,divOn Finset.univ f v=0 :=
  ordinary_oriented_integer_iff_mod3 G A hA
example : ¬∃ A,ExactOrientation truncGraph Finset.univ A ∧ IntegerNZ3On A :=
  trunc_no_oriented_integer_flow
example : IntNZ3Skew k33Actual := (integer_nz3_iff_mod3 k33Actual).mpr k33Actual_zero_modular
example : (∀ v : Fin 6,(intDiv k33Raw v : Three)=0) ∧ intDiv k33Raw 0=3 :=
  k33_raw_mod_not_int
#print axioms finite_rounding_of_unit_correction
#print axioms fractional_has_cycle
#print axioms cycle_unit_circulation
#print axioms fractional_unit_correction
#print axioms mod3_to_integer_nz3
#print axioms order_ge55_integer_nz3
#print axioms integer_nz3_to_mod3
#print axioms integer_nz3_iff_mod3
#print axioms ordinary_oriented_integer_iff_mod3
#print axioms degree_three_triangle_no_integer_nz3
#print axioms trunc_no_oriented_integer_flow
#print axioms k33Actual_integer
#print axioms k33_raw_mod_not_int
end P074
