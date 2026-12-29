import ProfileGapExact
import Mathlib.Combinatorics.SimpleGraph.Operations

open SimpleGraph SparsePartition
#print axioms SparsePartition.grouped_quota
#print axioms SparsePartition.pure_quota
#print axioms SparsePartition.even_quota_cap
#print axioms SparsePartition.even_pair_exact
#print axioms SparsePartition.triple_even_polynomial
#print axioms SparsePartition.three_even_exact
#print axioms SparsePartition.even_fourplus_strict
#print axioms SparsePartition.odd_pair_minus
#print axioms SparsePartition.odd_pair_plus
#print axioms SparsePartition.odd_minus_lower
#print axioms SparsePartition.odd_single_gap
#print axioms SparsePartition.odd_midpoint_minimum
#print axioms SparsePartition.triple_odd_polynomial
#print axioms SparsePartition.triple_odd_quota
#print axioms SparsePartition.three_odd_large
#print axioms SparsePartition.three_odd_small
#print axioms SparsePartition.three_odd_exact
#print axioms SparsePartition.three_closed_value
#print axioms SparsePartition.even_three_shore_iff
#print axioms SparsePartition.odd_three_shore_iff
#print axioms SparsePartition.strict_missing_cost
#print axioms SparsePartition.extremizer_complete
#print axioms SparsePartition.small_even_shores
#print axioms SparsePartition.small_odd_shores
#print axioms SparsePartition.all_even_shores
#print axioms SparsePartition.all_odd_shores
#print axioms SparsePartition.tripartition_extremizer_iff
#print axioms SparsePartition.tripartition_closed_maximum
#print axioms SparsePartition.maximum_succ_le
#print axioms SparsePartition.maximum_antitone_parts
#print axioms SparsePartition.four_small_odd_exact
#print axioms SparsePartition.fourplus_strict_all
#print axioms SparsePartition.low_linear_small
#print axioms SparsePartition.low_complement_single
#print axioms SparsePartition.small_parts_equal
#print axioms SparsePartition.fourplus_gap_exact

#check SparsePartition.three_closed_value
#check SparsePartition.tripartition_closed_maximum
#check SparsePartition.tripartition_extremizer_iff
#check SparsePartition.all_even_shores
#check SparsePartition.all_odd_shores
#check SparsePartition.extremizer_complete
#check SparsePartition.maximum_antitone_parts
#check SparsePartition.fourplus_gap_exact

def almostK99 : SimpleGraph (Fin 9 ⊕ Fin 9) :=
  completeBipartiteGraph (Fin 9) (Fin 9) \ edge (.inl 0) (.inr 0)

/-- The added comparison is genuinely on a native graph missing
    one cross edge, not just the cardinality profile. -/
theorem almostK99_strict :
    ∃ p : Fin 9 ⊕ Fin 9→Fin 3, balanced 6 p ∧ graphCost almostK99 p<81 := by
  have hle : almostK99≤completeBipartiteGraph (Fin 9) (Fin 9) := sdiff_le
  have hne : almostK99≠completeBipartiteGraph (Fin 9) (Fin 9) := by
    intro h
    have hh : (completeBipartiteGraph (Fin 9) (Fin 9)).Adj (.inl 0) (.inr 0) := by
      simp [completeBipartiteGraph]
    rw [←h] at hh
    simp [almostK99,SimpleGraph.sdiff_adj,SimpleGraph.edge_adj] at hh
  obtain ⟨c,hc,⟨p,hp,hscore⟩,_⟩ := native_minimum (k:=3) (m:=6) (a:=9) (by decide) (by decide) (by decide)
  have he : minimumValue 3 6 9=some 81 := midpoint_three_even (u:=3) (by decide)
  have hc' := Option.some.inj (hc.symm.trans he)
  rw [hc'] at hscore
  obtain ⟨p',hp',hs⟩ := strict_missing_cost hle hne 6 p hp (by rw [hscore]; decide)
  exact ⟨p',hp',by rw [hscore] at hs; exact hs⟩
#print axioms almostK99_strict

-- Sharp parity boundary and the finite exceptions, derived from terminal
-- theorems instead of rerunning their large finite profile tables.
example : maximumValue 3 21=some 12100 := by
  simpa [threeClosed,f,q] using three_closed_value (m:=21) (by decide)
example : maximumValue 3 23=some 17384 := by
  have h := three_odd_large (u:=11) (by decide)
  norm_num [oddTarget,f,q] at h
  exact h
example : ¬(12∈threeShores 23) := by
  rw [all_odd_shores (u:=11)]
  decide
example : 34∈threeShores 23 ∧ 35∈threeShores 23 := by
  rw [all_odd_shores (u:=11),all_odd_shores (u:=11)]
  decide
example : ∀ k≥4, maximumValue k 7=some 144 := by
  intro k hk
  simpa [threeClosed,f,q] using small_parts_equal (k:=k) (m:=7) (by omega) (by decide) (Or.inr rfl)
example : ∀ k≥4, ∃ c, maximumValue k 9=some c ∧ c<400 := by
  intro k hk
  simpa [threeClosed,f,q] using fourplus_strict_all (k:=k) (m:=9) hk (Or.inr (by decide))
