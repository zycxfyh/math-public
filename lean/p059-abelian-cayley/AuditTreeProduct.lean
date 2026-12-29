import TreeProductTerminal
namespace AbelianCayleyBound
example : residueColor (2:ZMod 3)=false ∧ residueColor ((2:ZMod 3)+1)=false ∧
    residueColor ((2:ZMod 3)+2)=true ∧ residueColor ((2:ZMod 3)+3)=false := by decide
example : ((4-1)+6)*(3+1)≤3*4*3 := leaf_factor_numeric 3 4 (by decide) (by decide)
example : ¬(((3-1)+6)*(3+1)≤3*3*3) := by decide
example : ¬(2+2≤3) := by decide
example (v w:Fin 4) : (SimpleGraph.pathGraph 4).dist v w≤3 := by
  simpa using tree_dist_card (SimpleGraph.isTree_pathGraph_add_one 3) v w
#print axioms first_color_special
#print axioms two_color_requests
#print axioms two_rung_requests
#print axioms mono_cons
#print axioms lift_mono
#print axioms two_block_product_paths
#print axioms root_orientation
#print axioms tree_unique_parent
#print axioms tree_up_tail
#print axioms tree_path_two_blocks
#print axioms rooted_tree_routes
#print axioms tree_dist_card
#print axioms tree_dist_root_bound
#print axioms cartesian_tree_witness
#print axioms cartesian_connected_factor
#print axioms cartesian_tree_radius
#print axioms tree_numeric
#print axioms leaf_factor_numeric
#print axioms leaf_product_degree
#print axioms odd_cartesian_leaf_factor
#check cartesian_connected_factor
#check cartesian_tree_radius
#check odd_cartesian_leaf_factor
#check leaf_product_degree
end AbelianCayleyBound