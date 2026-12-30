-- Candidate qualification input: independent audit.
import P060Original
import P060SharpCost
open Finset
open scoped BigOperators
open P060

#check P060.terminal_cover
#check P060.reach_terminal
#check P060.reach_invariants
#check P060.compressed_cover
#check P060.native_compressed_bound
#check P060.original_compressed_bound
#check P060.sharp_terminal_cost
#check P060.incident_card

#print axioms P060.count_layers
#print axioms P060.budget_eq_sum_min
#print axioms P060.terminal_cover
#print axioms P060.square_gain
#print axioms P060.reach_invariants
#print axioms P060.reach_terminal
#print axioms P060.compressed_cover
#print axioms P060.edge_cover_bound
#print axioms P060.native_compressed_bound
#print axioms P060.incident_card
#print axioms P060.mass_eq_incident
#print axioms P060.graph_right_degree
#print axioms P060.original_compressed_bound
#print axioms P060.staircase_cover_lower
#print axioms P060.sharp_terminal_cost

namespace P060Audit

def singleRows (i : ℕ) : Finset ℕ := {i}

-- Concrete square gain and edge mass preservation.
example : pot (range 2) singleRows = 2 := by decide
example : pot (range 2) (move singleRows 0 1) = 4 := by decide
example : mass (range 2) (move singleRows 0 1) = 2 := by decide

-- Two different cost regimes, including the empty corner.
example : budget 1 4 = 4 := by decide
example : budget 4 3 = 6 := by decide
example : budget 4 6 = 18 := by decide
example : budget 6 6 = 21 := by decide
example : budget 6 10 = 45 := by decide
example : budget 6 0 = 0 := by decide

example (L : Finset ℕ) (R : Finset Column)
    (h : Covers (range 10) (staircase 6) L R) :
    10 ≤ L.card+R.card := staircase_cover_lower (by decide) h

-- Genuine counterexample to dropping low-neighbourhood comparability.
theorem singleRows_not_chain : ¬ LowChain (range 3) singleRows 2 := by
  intro h
  have h' := h 0 (by decide) 1 (by decide) (by decide) (by decide)
  have hn : ¬ singleRows 0 ⊆ singleRows 1 := by decide
  have hm : ¬ singleRows 1 ⊆ singleRows 0 := by decide
  exact h'.elim hn hm

theorem singleRows_no_budget :
    ¬ ∃ L R, Covers (range 3) singleRows L R ∧
      budget 2 (L.card+R.card) ≤ mass (range 3) singleRows := by
  rintro ⟨L,R,hcov,hbound⟩
  have hs : range 3 ⊆ L∪R := by
    intro i hi
    exact mem_union.mpr (hcov i hi i (by simp [singleRows]))
  have h1 := card_le_card hs
  have h2 := card_union_le L R
  have h3 : 3 ≤ L.card+R.card := by simp only [card_range] at h1; omega
  have h4 := budget_mono (s:=2) h3
  have e1 : budget 2 3 = 5 := by decide
  have e2 : mass (range 3) singleRows = 3 := by decide
  omega

#print axioms P060Audit.singleRows_not_chain
#print axioms P060Audit.singleRows_no_budget
end P060Audit
