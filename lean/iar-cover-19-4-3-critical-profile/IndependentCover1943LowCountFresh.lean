import IARCover1943LowCountAudit
open scoped BigOperators
namespace IndependentCover1943LowCountFresh
open IARCover1943
theorem literal_42 (B : Fin 257 → Finset (Fin 19)) (h : Covers B) :
    ∃ a b : Fin 19, a ≠ b ∧ pairCount B a b = 12 ∧ RegularPairs B a b ∧
      (∑ x : Fin 19, ∑ y : Fin 19, ∑ z : Fin 19,
        if x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ z ∈ lowSet a b ∧
          x < y ∧ y < z ∧ tripleCount B x y z = 2 then (1 : Nat) else 0) = 42 :=
  critical_low_count B h
#print axioms literal_42
#print axioms low_sorted_partition
#print axioms low_ordered_six
#print axioms sum_low_partition
#print axioms low_excess_row
#print axioms critical_low_count
end IndependentCover1943LowCountFresh
