import FCMPSeparatorTough
import FCLovaszMultipartiteSix
import Mathlib.Tactic.NormNum
open FCMPSeparator FCLovaszMultipartite FCDominatingToughness SimpleGraph

private abbrev S := (cutU label6 0 2 : Set (Fin 6))
private theorem h0 : (0 : Fin 6) ∉ S := (cutU_retains label6 0 2).1
private theorem h2 : (2 : Fin 6) ∉ S := (cutU_retains label6 0 2).2

example : ¬ ((eraseEdge graph6 0 2).induce Sᶜ).Reachable ⟨0,h0⟩ ⟨2,h2⟩ :=
  (exact_separator label6 0 2 (by decide) S h0 h2).mpr (Or.inl (fun _ h => h))

example : (cutU label6 0 2).card = 3 := by
  unfold cutU outside label6
  decide +kernel

example : ¬ IsTough (eraseEdge graph6 0 2) 2 := by
  intro h
  have H := ((multipartite_tough_erase_iff label6 0 2 (by decide) 2).mp h).2
  have hC : (outside label6 0).card = 4 := by
    unfold outside label6
    decide +kernel
  change (2 : ℝ) * 2 ≤ min (((outside label6 0).card-1 : ℕ) : ℝ)
    (((outside label6 1).card-1 : ℕ) : ℝ) at H
  have H' := H.trans (min_le_left _ _)
  rw [hC] at H'
  norm_num at H'

#print axioms mem_cutU
#print axioms alive_edge
#print axioms no_edge_from_endpoint
#print axioms erased_symm
#print axioms isolated_reachable_eq
#print axioms exact_separator
#print axioms cutU_card
#print axioms cutU_retains
#print axioms multipartite_dominating
#print axioms separator_bound_iff
#print axioms multipartite_tough_erase_iff
