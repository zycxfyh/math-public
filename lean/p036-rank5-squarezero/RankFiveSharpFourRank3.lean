import RankFiveSharpFourRankDefs
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
theorem rank_4(x:V):rankResidual x 4=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem rank_5(x:V):rankResidual x 5=0:=by
  simp [rankResidual,coeff,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
#print axioms rank_4
#print axioms rank_5
end RankFiveSharpFourWitness
