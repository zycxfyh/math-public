import IARCover1943LowTriangles
open IARCover1943

#print axioms low_triangle_implies_edge
#print axioms low_edge_unique_triangle
#print axioms low_triangle_swap12
#print axioms low_triangle_swap23
#print axioms matching_edge_in_gaps
#print axioms critical_low_triangle_decomposition

example : (2 : Point) ∈ lowSet 0 1 := by decide
example : (0 : Point) ∉ lowSet 0 1 := by decide
example : (lowSet (0 : Point) 1).card = 17 := by decide
