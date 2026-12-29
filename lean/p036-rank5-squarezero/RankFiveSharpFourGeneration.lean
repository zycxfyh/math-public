import RankFiveSharpFourProd
import RankFiveDimThreeOriginal
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
theorem generation : RankFiveDimThreeAmbient.Generated m (b 0) := by
  intro P he hp
  have h1:m (b 0) (b 0)-b 0=b 1 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.sub_apply]
  have h2:m (b 0) (b 1)-(1/2:ℚ) • b 1=b 2 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have h3:m (b 1) (b 1)=b 3 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b]
  have h4:m (b 1) (b 3)=b 4 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b]
  have h5:m (b 0) (b 2)-(1/2:ℚ) • b 2=b 5 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have h6:m (b 0) (b 3)-(1/2:ℚ) • b 3=b 6 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have h7:m (b 1) (b 4)=b 7 := by
    funext i; fin_cases i <;> norm_num [m_apply,prod,b]
  have hm1:b 1∈P:=h1▸P.sub_mem (hp _ he _ he) he
  have hm2:b 2∈P:=h2▸P.sub_mem (hp _ he _ hm1) (P.smul_mem _ hm1)
  have hm3:b 3∈P:=h3▸hp _ hm1 _ hm1
  have hm4:b 4∈P:=h4▸hp _ hm1 _ hm3
  have hm5:b 5∈P:=h5▸P.sub_mem (hp _ he _ hm2) (P.smul_mem _ hm2)
  have hm6:b 6∈P:=h6▸P.sub_mem (hp _ he _ hm3) (P.smul_mem _ hm3)
  have hm7:b 7∈P:=h7▸hp _ hm1 _ hm4
  apply top_unique
  intro x _
  have hh:(∑i:Fin 8,x i • b i)=x := by funext j; fin_cases j <;> simp [b]
  rw [←hh]
  apply Submodule.sum_mem
  intro i _
  apply P.smul_mem
  fin_cases i <;> assumption


#print axioms generation
end RankFiveSharpFourWitness
