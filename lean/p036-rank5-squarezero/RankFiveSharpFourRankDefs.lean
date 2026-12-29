import RankFiveSharpFourProd
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
def coeff : ℕ→ℚ:=fun i=>if i=3 then -(5/2) else if i=2 then 9/4 else if i=1 then -(7/8) else 1/8
def rankResidual (x:V):V :=
  pp m x 4+∑j∈Finset.range 4,(coeff j*(wt x)^(4-j)) • pp m x j
end RankFiveSharpFourWitness
