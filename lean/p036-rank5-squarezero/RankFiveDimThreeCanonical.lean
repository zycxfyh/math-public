import RankFiveDimThreeGenetic
import RankFiveCanonical

namespace RankFiveDimThreeCanonical
open RankFiveGeneralBlock RankFiveAmbientRank
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

theorem genetic_dim_three_canonical [IsAlgClosed K] [FiniteDimensional K U]
    [FiniteDimensional K W]
    (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (hg:RankFiveCyclicPencil.Generated m)
    (hr:RankAtMostFive m weight) (hd:Module.finrank K W≤3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    RankFiveCanonical.CanonicalBasis m weight e :=
  RankFiveCanonical.flag_to_basis m weight e
    (RankFiveDimThreeGenetic.genetic_dim_three_closed m d h hg hr hd hTwo hThree)

#print axioms genetic_dim_three_canonical
end RankFiveDimThreeCanonical
