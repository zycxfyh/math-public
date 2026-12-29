import RankFiveSharpFourRankDefs
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
theorem rank_0(x:V):rankResidual x 0=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem rank_1(x:V):rankResidual x 1=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
#print axioms rank_0
#print axioms rank_1
end RankFiveSharpFourWitness
