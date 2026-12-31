import OPL144MatrixAudit
open OPL144 Module Matrix

/-- A separate consumer spells out the original two projected rank-one terms. -/
theorem actual_uniform_objective (W : Submodule F Ground) :
    coordinateValues W =
      {r | ∃ X : Submodule F Ground, X ≤ W ∧
        r = finrank F W - finrank F X +
          (min 1 (finrank F (X.map leftProjection)) +
           min 1 (finrank F (X.map rightProjection)))} := by
  ext r
  simp only [coordinateValues,Set.mem_setOf_eq,coordinateRank_uniform]

example :
    ∃ G : Matrix (Fin 2) Index8 (QuotientRing 11 2053),
      ∀ (m : Nat) (Y : Matrix (Fin m) Index8 F),
        let W := Submodule.span F (Set.range Y.row)
        IsLeast {r | ∃ X : Submodule F Ground, X ≤ W ∧
          r = finrank F W - finrank F X +
            (min 1 (finrank F (X.map leftProjection)) +
             min 1 (finrank F (X.map rightProjection)))}
          (G * (Y.transpose.map (algebraMap F (QuotientRing 11 2053)))).rank := by
  obtain ⟨G,hG⟩ := matrix_representation11
  refine ⟨G,fun m Y => ?_⟩
  dsimp only
  rw [← actual_uniform_objective]
  exact hG m Y

example :
    ∃ G : Matrix (Fin 2) Index8 (QuotientRing 13 8219),
      ∀ (m : Nat) (Y : Matrix (Fin m) Index8 F),
        let W := Submodule.span F (Set.range Y.row)
        IsLeast {r | ∃ X : Submodule F Ground, X ≤ W ∧
          r = finrank F W - finrank F X +
            (min 1 (finrank F (X.map leftProjection)) +
             min 1 (finrank F (X.map rightProjection)))}
          (G * (Y.transpose.map (algebraMap F (QuotientRing 13 8219)))).rank := by
  obtain ⟨G,hG⟩ := matrix_representation13
  refine ⟨G,fun m Y => ?_⟩
  dsimp only
  rw [← actual_uniform_objective]
  exact hG m Y

#print axioms actual_uniform_objective
