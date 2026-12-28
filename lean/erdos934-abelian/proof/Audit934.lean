import AbelianFourMainCandidate
open Erdos934.AbelianSix
open Erdos934.AbelianSix.ProofData

#check abelian4_order_classification
#check abelian4_edge_upper
#check abelian4_maximizers_iff
#check rep21A_edges
#check rep21B_edges
#check rep21A_connected
#check rep21B_connected
#check rep21A_degree
#check rep21B_degree
#check rep21A_line_bound
#check rep21B_line_bound
#check degree4_representatives_noniso
#check abelian6_order_classification
#check abelian6_edge_upper
#check abelian6_maximizers_iff
#check repA_edges
#check repB_edges
#check repA_connected
#check repB_connected
#check repA_degree
#check repB_degree
#check repA_native_line_bound
#check repB_native_line_bound
#check two_representatives_noniso
#check cyclic3_critical
#check noncyclic3_impossible
#check cyclic2_critical

#print axioms abelian4_order_classification
#print axioms abelian4_edge_upper
#print axioms abelian4_maximizers_iff
#print axioms rep21A_edges
#print axioms rep21B_edges
#print axioms degree4_representatives_noniso
#print axioms abelian6_order_classification
#print axioms abelian6_edge_upper
#print axioms abelian6_maximizers_iff
#print axioms repA_edges
#print axioms repB_edges
#print axioms two_representatives_noniso
#print axioms fastRows3_sound
#print axioms keysFromList3_sound
#print axioms cyclic3_critical
#print axioms noncyclic3_impossible
#print axioms cyclic2_critical

-- Actual old D6_C38 first stored row, not a newly searched witness.
example : fastRow3 D6_C38.decode 1 ⟨2,3,0,0,8⟩ = true := by rfl
-- The invalid target x=0 must fail, not be accepted by the faster checker.
example : fastRow3 D6_C38.decode 1 ⟨2,3,0,0,0⟩ = false := by rfl
-- Omission of the first row cannot pass complete normalized domain equality.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
example : (D6_C49.rows_1.drop 1).map (fun r => (r.b,r.c)) ≠
    expectedKeyList3 D6_C49.decode D6_C49.key D6_C49.W 1 := by decide
