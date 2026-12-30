import IARPetersenTerminal
namespace IARPetersen
theorem switched_mutant_trace_ne : traceSq hostA ≠ traceSq hostMutant := by
  rw [traceSq_controls.1,traceSq_controls.2.2]; decide
#print axioms petersen_simple
#print axioms hostA_simple
#print axioms hostB_simple
#print axioms incl_induced
#print axioms petersen_cubic
#print axioms hostB_degree5
#print axioms delete_bad
#print axioms image_degree
#print axioms ten_set_delete
#print axioms hostB_no_induced
#print axioms q_sq
#print axioms intertwine
#print axioms charpoly_rat
#print axioms charpoly_int
#print axioms original_iar_witness
#print axioms petersen_not_RS
#print axioms traceSq_controls
#print axioms switched_mutant_trace_ne
end IARPetersen
