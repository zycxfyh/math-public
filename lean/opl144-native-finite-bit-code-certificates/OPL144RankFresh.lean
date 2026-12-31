import OPL144RankAudit
open OPL144 Module

example :
    ∃ U V : Submodule F (QuotientRing 11 2053),
      finrank F U = 4 ∧ finrank F V = 4 ∧
      ∀ W : Submodule F (QuotientRing 11 2053 × QuotientRing 11 2053),
        W ≤ U.prod V →
        ∃ X : Submodule F (QuotientRing 11 2053 × QuotientRing 11 2053),
          X ≤ W ∧ finrank (QuotientRing 11 2053) (extendedSpan W) =
            finrank F W - finrank F X + projectionRank X := by
  obtain ⟨U,V,hU,hV,h⟩ := native11_rank_min
  exact ⟨U,V,hU,hV,fun W hW => (h W hW).1⟩

example :
    ∃ U V : Submodule F (QuotientRing 13 8219),
      finrank F U = 4 ∧ finrank F V = 4 ∧
      ∀ W : Submodule F (QuotientRing 13 8219 × QuotientRing 13 8219),
        W ≤ U.prod V →
        ∃ X : Submodule F (QuotientRing 13 8219 × QuotientRing 13 8219),
          X ≤ W ∧ finrank (QuotientRing 13 8219) (extendedSpan W) =
            finrank F W - finrank F X + projectionRank X := by
  obtain ⟨U,V,hU,hV,h⟩ := native13_rank_min
  exact ⟨U,V,hU,hV,fun W hW => (h W hW).1⟩
