import RankFiveSharpFourRankDefs
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
theorem rank_2(x:V):rankResidual x 2=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem rank_3(x:V):rankResidual x 3=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
#print axioms rank_2
#print axioms rank_3
end RankFiveSharpFourWitness
