import IARCover1943Audit
open IARCover1943
namespace IndependentCover1943Fresh
theorem literal_profile (B : Fin 257 → Finset (Fin 19))
    (h4 : ∀ b, (B b).card = 4)
    (hc : ∀ x y z : Fin 19, x ≠ y → x ≠ z → y ≠ z →
      ∃ b, x ∈ B b ∧ y ∈ B b ∧ z ∈ B b) :
    ∃ a b : Fin 19, a ≠ b ∧ pointCount B a = 55 ∧
      pointCount B b = 55 ∧
      (∀ x, x ≠ a → x ≠ b → pointCount B x = 54) ∧
      pairCount B a b = 12 ∧
      (∀ x y, x ≠ y → ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
        pairCount B x y = 9) := critical_profile B ⟨h4,hc⟩
#print axioms literal_profile
#print axioms IARCover1943.summand_le
#print axioms IARCover1943.pair_le
#print axioms IARCover1943.triple_le
#print axioms IARCover1943.unique_excess_pair
#print axioms IARCover1943.sum_indicator
#print axioms IARCover1943.point_total
#print axioms IARCover1943.pair_symm
#print axioms IARCover1943.pair_diag
#print axioms IARCover1943.pair_row
#print axioms IARCover1943.triple_row
#print axioms IARCover1943.triple_lower
#print axioms IARCover1943.pair_lower
#print axioms IARCover1943.point_lower
#print axioms IARCover1943.point_restore
#print axioms IARCover1943.pair_restore
#print axioms IARCover1943.base_row
#print axioms IARCover1943.point_excess_total
#print axioms IARCover1943.pair_excess_row
#print axioms IARCover1943.pair_excess_symm
#print axioms IARCover1943.pair_excess_diag
#print axioms IARCover1943.critical_profile
end IndependentCover1943Fresh
