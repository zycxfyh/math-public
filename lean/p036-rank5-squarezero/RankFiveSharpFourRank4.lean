import RankFiveSharpFourRankDefs
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
theorem rank_6(x:V):rankResidual x 6=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem rank_7(x:V):rankResidual x 7=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
#print axioms rank_6
#print axioms rank_7
end RankFiveSharpFourWitness
