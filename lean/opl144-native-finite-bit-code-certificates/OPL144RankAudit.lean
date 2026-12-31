import OPL144RankSpan

namespace OPL144
open Module
noncomputable section

/-- Literal rank-min on all subspaces of the accepted degree-11 pair. -/
theorem native11_rank_min :
    ∃ U V : Submodule F (QuotientRing 11 2053),
      finrank F U=4 ∧ finrank F V=4 ∧
      ∀ W : Submodule F (QuotientRing 11 2053 × QuotientRing 11 2053),
        W ≤ U.prod V →
        IsLeast (sumRankValues W) (finrank (QuotientRing 11 2053) (extendedSpan W)) := by
  letI : FiniteDimensional F (QuotientRing 11 2053) :=
    Module.finite_of_finrank_pos (by rw [native_finrank11]; decide)
  obtain ⟨U,V,hU,hV,hI⟩ := native11_spaces
  exact ⟨U,V,hU,hV,fun W hW => original_sum_rank_min hI W hW⟩

/-- Literal rank-min on all subspaces of the accepted degree-13 pair. -/
theorem native13_rank_min :
    ∃ U V : Submodule F (QuotientRing 13 8219),
      finrank F U=4 ∧ finrank F V=4 ∧
      ∀ W : Submodule F (QuotientRing 13 8219 × QuotientRing 13 8219),
        W ≤ U.prod V →
        IsLeast (sumRankValues W) (finrank (QuotientRing 13 8219) (extendedSpan W)) := by
  letI : FiniteDimensional F (QuotientRing 13 8219) :=
    Module.finite_of_finrank_pos (by rw [native_finrank13]; decide)
  obtain ⟨U,V,hU,hV,hI⟩ := native13_spaces
  exact ⟨U,V,hU,hV,fun W hW => original_sum_rank_min hI W hW⟩

end
end OPL144

open OPL144
#print axioms projectionRank_le_two
#print axioms projectionRank_bot
#print axioms projectionRank_pos
#print axioms sumRank_least
#print axioms wedge_zero_smul
#print axioms extendedSpan_top_of_pair
#print axioms extendedSpan_line
#print axioms wedge_axis
#print axioms wedge_dim_one
#print axioms wedge_nonzero_pair
#print axioms extendedSpan_rank_formula
#print axioms original_sum_rank_min
#print axioms native11_rank_min
#print axioms native13_rank_min

example : wedge ((1,0) : ZMod 2 × ZMod 2) (0,1) = 1 := by decide
example : wedge ((1,1) : ZMod 2 × ZMod 2) (1,1) = 0 := by decide
