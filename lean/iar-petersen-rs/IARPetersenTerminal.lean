import IARPetersenSpectrum
namespace IARPetersen
def RS (P : Graph 10) : Prop :=
  ∀ (n : Nat) (A B : Graph n), simple A → simple B →
    (matZ A).charpoly = (matZ B).charpoly →
      ((∃ f : Fin 10 → Fin n, induced P A f) ↔ (∃ f : Fin 10 → Fin n, induced P B f))
theorem original_iar_witness : ∃ A B : Graph 11,
    simple A ∧ simple B ∧ (matZ A).charpoly = (matZ B).charpoly ∧
    (∃ f : Fin 10 → Fin 11, induced petersen A f) ∧
    ¬ (∃ f : Fin 10 → Fin 11, induced petersen B f) :=
  ⟨hostA,hostB,hostA_simple,hostB_simple,charpoly_int,⟨incl,incl_induced⟩,hostB_no_induced⟩
theorem petersen_not_RS : ¬ RS petersen := by
  intro h
  exact hostB_no_induced ((h 11 hostA hostB hostA_simple hostB_simple charpoly_int).mp
    ⟨incl,incl_induced⟩)
end IARPetersen
