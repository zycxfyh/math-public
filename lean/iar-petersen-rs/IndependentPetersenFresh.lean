import IARPetersenAudit

open IARPetersen

namespace IndependentPetersenAudit

theorem witness_in_requested_range :
    ∃ (n : Nat) (A B : Graph n), 10 ≤ n ∧ n ≤ 18 ∧
      simple A ∧ simple B ∧ (matZ A).charpoly = (matZ B).charpoly ∧
      (∃ f : Fin 10 → Fin n, induced petersen A f) ∧
      ¬ (∃ f : Fin 10 → Fin n, induced petersen B f) := by
  obtain ⟨A,B,hA,hB,hp,hi,hn⟩ := original_iar_witness
  exact ⟨11,A,B,by decide,by decide,hA,hB,hp,hi,hn⟩

theorem concrete_witness :
    simple hostA ∧ simple hostB ∧
    (matZ hostA).charpoly = (matZ hostB).charpoly ∧
    induced petersen hostA incl ∧
    ¬ (∃ f : Fin 10 → Fin 11, induced petersen hostB f) :=
  ⟨hostA_simple,hostB_simple,charpoly_int,incl_induced,hostB_no_induced⟩

theorem concrete_mutant : traceSq hostA = 44 ∧
    traceSq hostB = 44 ∧ traceSq hostMutant = 42 ∧
    traceSq hostA ≠ traceSq hostMutant :=
  ⟨traceSq_controls.1,traceSq_controls.2.1,traceSq_controls.2.2,switched_mutant_trace_ne⟩

#print axioms petersen_simple
#print axioms hostA_simple
#print axioms hostB_simple
#print axioms hostMutant_simple
#print axioms incl_induced
#print axioms petersen_cubic
#print axioms hostB_degree5
#print axioms delete_bad
#print axioms image_degree
#print axioms ten_set_delete
#print axioms hostB_no_induced
#print axioms q_sq_entries
#print axioms q_sq
#print axioms intertwine_entries
#print axioms intertwine
#print axioms charpoly_rat
#print axioms charpoly_int
#print axioms original_iar_witness
#print axioms petersen_not_RS
#print axioms traceSq_controls
#print axioms switched_mutant_trace_ne
#print axioms witness_in_requested_range
#print axioms concrete_witness
#print axioms concrete_mutant
end IndependentPetersenAudit
