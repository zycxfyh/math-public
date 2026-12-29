import AllOddCartesian
open Finset
namespace AbelianCayleyBound
open Classical in
theorem triangle_original_controls (Y:SimpleGraph V) [Fintype V] (hY:Y.Connected) :
    OrientationBound ((originalGraph ({1,2}:Finset (ZMod 3)) (by decide) (by decide)) □ Y)
      (((originalGraph ({1,2}:Finset (ZMod 3)) (by decide) (by decide)) □ Y).minDegree+1)
      (3*Fintype.card (ZMod 3×V)) := by
  have hg:AddSubgroup.closure (↑({1,2}:Finset (ZMod 3)):Set (ZMod 3))=⊤:=by
    apply top_le_iff.mp
    intro x hx
    fin_cases x
    · exact AddSubgroup.zero_mem _
    · apply AddSubgroup.subset_closure
      change (1:ZMod 3)∈({1,2}:Finset (ZMod 3))
      simp
    · apply AddSubgroup.subset_closure
      change (2:ZMod 3)∈({1,2}:Finset (ZMod 3))
      simp

  exact odd_cartesian_all ({1,2}:Finset (ZMod 3)) (by decide) (by decide) hg
    (by simp) (by simp) Y hY

open Classical in
example := triangle_original_controls (SimpleGraph.pathGraph 2) (SimpleGraph.isTree_pathGraph_add_one 1).connected
open Classical in
example := triangle_original_controls (SimpleGraph.pathGraph 3) (SimpleGraph.isTree_pathGraph_add_one 2).connected
example : ∀x y:Fin 3×Fin 2,y∈witnessReach prismArrow x 4 := prism_reach
example : ∀x y:Fin 3×Fin 3,y∈witnessReach stripArrow x 6 := strip_reach
example : (2+smallFactorCost 12 5)*(3+5)≤9*12 :=
  triangle_small_scalar ⟨12,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide)
example : ¬((2+factorAdjustment 12 2)*(3+5)≤9*12) := by decide
#print axioms degree_distance_remainder
#print axioms degree_diameter_improved
#print axioms paired_vertical_step
#print axioms paired_vertical_walk
#print axioms cartesian_paired
#print axioms triangle_small_scalar
#print axioms small_regular_cases
#print axioms small_regular_numeric
#print axioms odd_cartesian_small_factor
#print axioms witness_reach_sound
#print axioms prism_orientation
#print axioms strip_orientation
#print axioms prism_reach
#print axioms strip_reach
#print axioms prism_paths
#print axioms strip_paths
#print axioms pull_rel_path
#print axioms rel_cast_length
#print axioms transport_paths
#print axioms transport_orientation
#print axioms triangle_horizontal_complete
#print axioms complete_from_degree
#print axioms three_path_labels
#print axioms triangle_prism_transport
#print axioms triangle_strip_transport
#print axioms bound_from_product_arrows
#print axioms odd_cartesian_all_given_min
#print axioms odd_cartesian_all
#print axioms triangle_original_controls
#check odd_cartesian_all
end AbelianCayleyBound