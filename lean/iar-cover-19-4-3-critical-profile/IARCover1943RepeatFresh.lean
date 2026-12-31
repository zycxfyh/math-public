import IARCover1943RepeatAudit
open IARCover1943
open scoped BigOperators
namespace IndependentCover1943RepeatFresh

theorem literal_count_nodup (B : Fin 257 → Finset (Fin 19))
    (h4 : ∀ b, (B b).card = 4)
    (hc : ∀ x y z : Fin 19, x ≠ y → x ≠ z → y ≠ z →
      ∃ b, x ∈ B b ∧ y ∈ B b ∧ z ∈ B b) :
    Function.Injective B ∧ (∀ x y z : Fin 19, tripleCount B x y z ≤ 2) ∧
    (∑ x : Fin 19, ∑ y : Fin 19, ∑ z : Fin 19,
      if x < y ∧ y < z ∧ tripleCount B x y z = 2 then (1 : Nat) else 0) = 59 :=
  ⟨no_duplicate_blocks B ⟨h4,hc⟩,
    triple_multiplicity_le_two B ⟨h4,hc⟩,
    exact_repeat_count B ⟨h4,hc⟩⟩

theorem literal_matchings (B : Fin 257 → Finset (Fin 19))
    (h4 : ∀ b, (B b).card = 4)
    (hc : ∀ x y z : Fin 19, x ≠ y → x ≠ z → y ≠ z →
      ∃ b, x ∈ B b ∧ y ∈ B b ∧ z ∈ B b) :
    ∃ a b : Fin 19, a ≠ b ∧ (exceptionalSet B a b).card = 7 ∧
      (gapSet B a b).card = 10 ∧
      (∀ x ∈ gapSet B a b, ∃ y, y ∈ gapSet B a b ∧ y ≠ x ∧
        tripleExcess B a x y = 1 ∧ ∀ z, tripleExcess B a x z = 1 → z = y) ∧
      (∀ x ∈ gapSet B a b, ∃ y, y ∈ gapSet B a b ∧ y ≠ x ∧
        tripleExcess B b x y = 1 ∧ ∀ z, tripleExcess B b x z = 1 → z = y) ∧
      (∀ x ∈ gapSet B a b, ∀ y, x ≠ y →
        ¬ (tripleExcess B a x y = 1 ∧ tripleExcess B b x y = 1)) :=
  critical_matchings B ⟨h4,hc⟩

#print axioms literal_count_nodup
#print axioms literal_matchings
#print axioms IARCover1943.triple_restore
#print axioms IARCover1943.triple_swap12
#print axioms IARCover1943.triple_swap23
#print axioms IARCover1943.excess_swap12
#print axioms IARCover1943.excess_swap23
#print axioms IARCover1943.excess_zero_repeat
#print axioms IARCover1943.triple_base_row
#print axioms IARCover1943.excess_row
#print axioms IARCover1943.ordinary_excess_row
#print axioms IARCover1943.unique_positive_in_unit_row
#print axioms IARCover1943.ordinary_excess_bound
#print axioms IARCover1943.all_excess_binary
#print axioms IARCover1943.triple_multiplicity_le_two
#print axioms IARCover1943.sum3_add
#print axioms IARCover1943.sum3_swap12
#print axioms IARCover1943.sum3_swap23
#print axioms IARCover1943.sum3_swap13
#print axioms IARCover1943.triple_total
#print axioms IARCover1943.triple_base_total
#print axioms IARCover1943.total_excess_ordered
#print axioms IARCover1943.sorted_partition
#print axioms IARCover1943.ordered_six_sorted
#print axioms IARCover1943.exact_repeated_triples
#print axioms IARCover1943.sortedExcess_is_indicator
#print axioms IARCover1943.exact_repeat_count
#print axioms IARCover1943.duplicate_triple_ge_two
#print axioms IARCover1943.no_duplicate_blocks
#print axioms IARCover1943.exceptional_card
#print axioms IARCover1943.low_mem
#print axioms IARCover1943.exceptional_subset
#print axioms IARCover1943.gap_card
#print axioms IARCover1943.gap_mem
#print axioms IARCover1943.gap_swap
#print axioms IARCover1943.ordinary_of_low
#print axioms IARCover1943.matching_at_a
#print axioms IARCover1943.matching_disjoint
#print axioms IARCover1943.matching_symm
#print axioms IARCover1943.regular_swap
#print axioms IARCover1943.critical_matchings
end IndependentCover1943RepeatFresh
