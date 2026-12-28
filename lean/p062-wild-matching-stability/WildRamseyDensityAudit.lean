import WildRamseyOriginalDensity
import Mathlib.Tactic.FinCases

namespace WildRamseyDensityAudit
open Classical WildRamseyOrderedBlocks WildRamseySameColour WildRamseyMaximumBridge
open WildRamseyTwoLayer WildRamseyCanonicalPrefix WildRamseyThreshold
open WildRamseyOriginalDensity
noncomputable section

theorem triangle_nonbipartite : Nonbipartite (SimpleGraph.completeGraph (Fin 3)) := by
  intro p
  by_cases h01 : p 0=p 1
  · exact ⟨0,1,(SimpleGraph.top_adj 0 1).mpr (by decide),h01⟩
  · by_cases h02 : p 0=p 2
    · exact ⟨0,2,(SimpleGraph.top_adj 0 2).mpr (by decide),h02⟩
    · have h12 : p 1=p 2 := by
        cases h0:p 0 <;> cases h1:p 1 <;> cases h2:p 2 <;> simp_all
      exact ⟨1,2,(SimpleGraph.top_adj 1 2).mpr (by decide),h12⟩

/-- Actual native matching-deletion connectivity on K3, with all legal
    matchings considered, not just the chosen doubled witness. -/
theorem triangle_matching_immune : MatchingImmune (SimpleGraph.completeGraph (Fin 3)) := by
  intro M hm
  refine SimpleGraph.Connected.mk ?_
  intro x y
  by_cases he : x=y
  · subst y
    exact SimpleGraph.Reachable.refl x
  · by_cases hM : M.Adj x y
    · have hc : ({x,y}:Finset (Fin 3)).card < (Finset.univ : Finset (Fin 3)).card := by
        calc
          ({x,y}:Finset (Fin 3)).card ≤ ({y}:Finset (Fin 3)).card+1 := Finset.card_insert_le _ _
          _ < (Finset.univ : Finset (Fin 3)).card := by simp
      obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have hzx : z≠x := fun h=>hz (Finset.mem_insert.mpr (Or.inl h))
      have hzy : z≠y := fun h=>hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      have h1 : ¬M.Adj x z := fun h=>hzy (hm.eq_of_adj_left h hM)
      have h2 : ¬M.Adj z y := fun h=>hzx (hm.eq_of_adj_right h hM)
      have a : ((SimpleGraph.completeGraph (Fin 3)).deleteEdges M.edgeSet).Adj x z :=
        SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.top_adj x z).mpr hzx.symm,
          fun h=>h1 (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩
      have b : ((SimpleGraph.completeGraph (Fin 3)).deleteEdges M.edgeSet).Adj z y :=
        SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.top_adj z y).mpr hzy,
          fun h=>h2 (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩
      exact a.reachable.trans b.reachable
    · exact (SimpleGraph.deleteEdges_adj.mpr
        ⟨(SimpleGraph.top_adj x y).mpr he,fun h=>hM (SimpleGraph.Subgraph.mem_edgeSet.mp h)⟩).reachable

theorem triangle_density_nonvacuous (ε : ℝ) (hε : 0<ε) :
    Filter.Tendsto (fun N : ℕ=>(((Finset.range N).filter (fun j=>ε≤
      1-Real.log (W (SimpleGraph.completeGraph (Fin 3)) (j+1):ℝ)/
        Real.log (R (SimpleGraph.completeGraph (Fin 3)) (j+1):ℝ))).card:ℝ)/(N:ℝ))
      Filter.atTop (nhds 0) := by
  convert original_density (SimpleGraph.completeGraph (Fin 3))
    triangle_nonbipartite triangle_matching_immune ε hε using 1

theorem k2_nonbipartite_fails : ¬Nonbipartite (SimpleGraph.completeGraph (Fin 2)) := by
  intro h
  obtain ⟨x,y,hxy,he⟩ := h (fun t=>t.val==0)
  have hne := (SimpleGraph.top_adj x y).mp hxy
  fin_cases x <;> fin_cases y <;> simp_all

theorem empty_two_not_maximum : ¬Maximum (⊥ : (SimpleGraph.completeGraph (Fin 2)).Subgraph) := by
  intro hm
  have hh := (maximum_iff_support _).mp hm
  have h := hh.2 (canonicalMatching 2) (canonical_matching 2)
  rw [canonical_support_card] at h
  have he : Nat.card (⊥ : (SimpleGraph.completeGraph (Fin 2)).Subgraph).verts=0 := by simp
  omega

theorem odd_native_edge_count : EdgeCount (canonicalMatching 3)=1 := by
  have h := twice_edges (canonicalMatching 3) (canonical_matching 3)
  rw [canonical_support_card] at h
  omega

#check WildRamseyMaximumBridge.maximum_exists
#check WildRamseyMaximumBridge.twice_edges
#check WildRamseyTwoLayer.immunity_no_matching_cut
#check WildRamseyTwoLayer.two_layer_bad
#check WildRamseyCanonicalPrefix.all_prefix_bad
#check WildRamseyCanonicalPrefix.original_least_doubled_bound
#check WildRamseyThreshold.ramsey_at_bound
#check WildRamseyOriginalDensity.R_least
#check WildRamseyOriginalDensity.W_least
#check WildRamseyOriginalDensity.doubled_original
#check WildRamseyOriginalDensity.original_bad_count
#check WildRamseyOriginalDensity.original_density
#check triangle_density_nonvacuous
#print axioms WildRamseyMaximumBridge.maximum_exists
#print axioms WildRamseyMaximumBridge.twice_edges
#print axioms WildRamseyTwoLayer.immunity_no_matching_cut
#print axioms WildRamseyTwoLayer.two_layer_bad
#print axioms WildRamseyCanonicalPrefix.canonical_is_maximum
#print axioms WildRamseyCanonicalPrefix.all_prefix_bad
#print axioms WildRamseyCanonicalPrefix.original_least_doubled_bound
#print axioms WildRamseyThreshold.ramsey_at_bound
#print axioms WildRamseyOriginalDensity.R_least
#print axioms WildRamseyOriginalDensity.W_least
#print axioms WildRamseyOriginalDensity.doubled_original
#print axioms WildRamseyOriginalDensity.original_bad_count
#print axioms WildRamseyOriginalDensity.original_density
#print axioms triangle_nonbipartite
#print axioms triangle_matching_immune
#print axioms triangle_density_nonvacuous
#print axioms k2_nonbipartite_fails
#print axioms empty_two_not_maximum
#print axioms odd_native_edge_count
end
end WildRamseyDensityAudit
