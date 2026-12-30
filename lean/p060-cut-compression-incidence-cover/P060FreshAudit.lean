import P060Original
import P060SharpCost
import P060Audit

open Finset
open P060
namespace P060Fresh

/-- Exact original degree cap in the sharp terminal incidence construction.
This is a cover-cost sharpness theorem, not linear-forest sharpness. -/
theorem sharp_original_cap (a r : ℕ) (ha : 1 ≤ a) :
    ∃ (N : ℕ → Finset Column) (T : Finset Column),
      (∀ i ∈ range r, N i ⊆ T) ∧
      LowChain (range r) N (a/2+1) ∧
      (∀ i ∈ range r, (N i).card ≤ a) ∧
      mass (range r) N = budget (a/2+1) r ∧
      (∀ L R, Covers (range r) N L R → r ≤ L.card+R.card) ∧
      Covers (range r) N (range r) ∅ := by
  obtain ⟨T,hT⟩ := finite_columns (a/2+1) r
  obtain ⟨hc,hd,hm,hl,hu⟩ := sharp_terminal_cost (a/2+1) r (by omega)
  exact ⟨staircase (a/2+1),T,hT,hc,fun i hi => (hd i hi).trans (by omega),hm,hl,hu⟩

#check P060.original_compressed_bound
#check P060.sharp_terminal_cost
#check sharp_original_cap
#check P060Audit.singleRows_no_budget
#print axioms P060.original_compressed_bound
#print axioms P060.sharp_terminal_cost
#print axioms P060.degree_congr
#print axioms P060.incident_congr
#print axioms P060Audit.singleRows_no_budget
#print axioms sharp_original_cap

end P060Fresh
