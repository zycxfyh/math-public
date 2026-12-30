import P074BoundaryAudit
open P074 SimpleGraph Finset
#check no_k6_order_le54
#check order_ge55_has_k6
#print axioms clique_card_bound
#print axioms vertex_in_triangle
#print axioms triangle_indep_triple_free_card
#print axioms proper_attach_count
#print axioms attachment_class_bound
#print axioms common_triangle_bound
#print axioms anticomplete_triangle_free
#print axioms remote_count
#print axioms no_k6_order_le54
#print axioms order_ge55_has_k6
#print axioms two_triangle_guard_essential
#print axioms complete55_positive
theorem fresh_positive : ∃ T : Finset (Fin 55),
    (completeGraph (Fin 55)).IsNClique 6 T := complete55_positive.2.2.2
theorem fresh_guard_failure : 54<Fintype.card (Fin 14 × Fin 4) ∧ ¬NoTwoTriangles cluster56 :=
    two_triangle_guard_essential.2.2.2
#print axioms fresh_positive
#print axioms fresh_guard_failure
