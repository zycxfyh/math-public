import P105UnitizationRegular
import Mathlib.Tactic.NormNum

namespace P105
open Filter
open scoped Topology

theorem KB_real : KB ℝ := by
  intro u hu _ hbound
  obtain ⟨B,hB⟩ := hbound
  have hb : BddAbove (Set.range u) := ⟨B,by
    rintro _ ⟨i,rfl⟩
    exact (le_abs_self (u i)).trans (by simpa [Real.norm_eq_abs] using hB i)⟩
  exact ⟨⨆ i,u i,tendsto_atTop_ciSup hu hb⟩

/-- The order in the theorem is not the product order. -/
theorem unitization_not_product_order :
    uLe ((0 : ℝ),0) (-1,1) ∧ ¬(((0 : ℝ),0)≤(-1,1)) := by
  constructor
  · norm_num [uLe,negPart_def,Real.norm_eq_abs]
  · intro h
    have : (0 : ℝ)≤ -1 := h.1
    norm_num at this

theorem exact_gauge_control : gauge ((-2 : ℝ),1)=1 := by
  norm_num [gauge,posPart_def,negPart_def,Real.norm_eq_abs]

theorem scalar_regular_example
    (z : ℕ → ℝ × ℝ) (ha : UAntitone z) (hb : UBounded z) :
    ∃ w,Tendsto z atTop (𝓝 w) := regular_antitone KB_real z ha hb

#print axioms cauchy_of_all_chain_convergent
#print axioms almost_antitone_seq
#print axioms almost_antitone_net
#print axioms unit_interval_iff
#print axioms gauge_bounds
#print axioms nearest_positive
#print axioms regular_antitone_lower
#print axioms regular_monotone_upper
#print axioms standard_regular_seq_iff_KB
#print axioms regular_antitone
#print axioms order_continuous
#print axioms regular_seq_iff_KB
#print axioms scalar_regular_example
#print axioms unitization_not_product_order
#print axioms exact_gauge_control
end P105
