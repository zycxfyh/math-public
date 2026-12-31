import OPL144Matrix
namespace OPL144
open Module Matrix
noncomputable section

/-- Original matrix representation of U_{1,4}(2) ⊕ U_{1,4}(2)
    over the proved degree-11 field, with 8 columns indexed as 4+4. -/
theorem matrix_representation11 :
    ∃ G : Matrix (Fin 2) Index8 (QuotientRing 11 2053),
      ∀ (m : Nat) (Y : Matrix (Fin m) Index8 F),
        IsLeast (coordinateValues (Submodule.span F (Set.range Y.row)))
          (G * (Y.transpose.map (algebraMap F (QuotientRing 11 2053)))).rank := by
  letI : FiniteDimensional F (QuotientRing 11 2053) :=
    Module.finite_of_finrank_pos (by rw [native_finrank11]; decide)
  obtain ⟨U,V,hU,hV,hI⟩ := native11_spaces
  let u := Module.finBasisOfFinrankEq F U hU
  let v := Module.finBasisOfFinrankEq F V hV
  exact ⟨blockGenerator u v,fun m Y => block_matrix_represents u v hI Y⟩

/-- The same original direct sum over the proved degree-13 field. -/
theorem matrix_representation13 :
    ∃ G : Matrix (Fin 2) Index8 (QuotientRing 13 8219),
      ∀ (m : Nat) (Y : Matrix (Fin m) Index8 F),
        IsLeast (coordinateValues (Submodule.span F (Set.range Y.row)))
          (G * (Y.transpose.map (algebraMap F (QuotientRing 13 8219)))).rank := by
  letI : FiniteDimensional F (QuotientRing 13 8219) :=
    Module.finite_of_finrank_pos (by rw [native_finrank13]; decide)
  obtain ⟨U,V,hU,hV,hI⟩ := native13_spaces
  let u := Module.finBasisOfFinrankEq F U hU
  let v := Module.finBasisOfFinrankEq F V hV
  exact ⟨blockGenerator u v,fun m Y => block_matrix_represents u v hI Y⟩

end
end OPL144

open OPL144
#print axioms blockMap_injective
#print axioms blockMap_first_zero
#print axioms blockMap_second_zero
#print axioms leftZero_iff_finrank
#print axioms rightZero_iff_finrank
#print axioms coordinateRank_uniform
#print axioms mapped_projectionRank
#print axioms mapped_finrank
#print axioms coordinate_values_eq
#print axioms coordinate_span_rank
#print axioms ground_expansion
#print axioms generator_column
#print axioms span_mapped_rows
#print axioms block_matrix_rank
#print axioms block_matrix_represents
#print axioms matrix_representation11
#print axioms matrix_representation13

-- Native concrete matrix control: using two coordinate generators gives rank 2.
example : Matrix.rank (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 2 := by simp
example : Matrix.rank (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by simp
