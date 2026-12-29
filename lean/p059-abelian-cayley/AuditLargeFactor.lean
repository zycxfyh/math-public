import LargeFactorTerminal
namespace AbelianCayleyBound
example : (2+factorAdjustment 19 3)*(3+5)≤3*3*19 :=
  (large_factor_numeric 3 3 5 19 3 (factorAdjustment 19 3) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
example : (2+factorAdjustment 25 4)*(3+5)<3*3*25 :=
  (large_factor_numeric 3 3 5 25 4 (factorAdjustment 25 4) 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2 (by decide)
example : (4+factorAdjustment 8 2)*(3+3)<3*5*8 :=
  (large_factor_numeric 5 3 3 8 2 (factorAdjustment 8 2) 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2 (by decide)
-- Arithmetic controls; these are not counterexamples to the graph conjecture.
example : ¬((2+factorAdjustment 18 3)*(3+5)≤3*3*18) := by decide
example : ¬((2+factorAdjustment 24 4)*(3+5)<3*3*24) := by decide
example : ∃o:Fin 4,∀v:Fin 4,(SimpleGraph.pathGraph 4).dist o v≤(SimpleGraph.pathGraph 4).radius.toNat :=
  native_radius_attained _ (SimpleGraph.isTree_pathGraph_add_one 3).connected
#print axioms shortest_root_down
#print axioms radius_root_routes
#print axioms native_radius_attained
#print axioms cartesian_native_radius
#print axioms odd_cartesian_radius_criterion
#print axioms shortest_prefix_dist
#print axioms degree_distance_packing
#print axioms degree_diameter_bound
#print axioms degree_diameter_walk
#print axioms factorAdjustment_bounds
#print axioms factor_base_five
#print axioms factor_strict_general
#print axioms factor_base_hfive
#print axioms factor_degree_two_strict
#print axioms triangle_factor_bounds
#print axioms large_factor_numeric
#print axioms horizontal_odd_data_three
#print axioms cartesian_packing_adjustment
#print axioms odd_cartesian_large_factor
#check cartesian_native_radius
#check odd_cartesian_radius_criterion
#check degree_diameter_bound
#check odd_cartesian_large_factor
end AbelianCayleyBound