import RankFiveSharpFourGeneration
import RankFiveSharpFourRank1
import RankFiveSharpFourRank2
import RankFiveSharpFourRank3
import RankFiveSharpFourRank4
noncomputable section
namespace RankFiveSharpFourWitness
open RankFiveAmbientRank
open scoped BigOperators
theorem rank_five : TrainAt m wt 4 := by
  refine ⟨coeff,?_⟩
  intro x
  change rankResidual x=0
  funext i
  fin_cases i <;> first | exact rank_0 x | exact rank_1 x | exact rank_2 x | exact rank_3 x | exact rank_4 x | exact rank_5 x | exact rank_6 x | exact rank_7 x
theorem no_degree_four : ¬ TrainAt m wt 3 := by
  rintro ⟨c,h⟩
  have hh:=congrFun (h (b 0)) 5
  norm_num [b,Finset.sum_range_succ,m_apply,pp_succ,prod,wt,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] at hh
theorem exact_rank_five : IsLeast {r:ℕ|TrainAt m wt r} 4 := by
  refine ⟨rank_five,?_⟩
  intro r hr
  by_contra! hh
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le (show r≤3 by omega)
  have hpad:∀k,TrainAt m wt (r+k):=by
    intro k; induction k with
    | zero => simpa using hr
    | succ k ih => exact train_succ m wt ih
  exact no_degree_four (hn.symm ▸ hpad n)

def second : LinearMap.ker wt →ₗ[ℚ] ℚ where
  toFun x:=x.1 1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def S : Submodule ℚ (LinearMap.ker wt) := LinearMap.ker second
def mkS (x:V) (h0:x 0=0) (h1:x 1=0) : S := ⟨⟨x,h0⟩,h1⟩
theorem wt_surj : Function.Surjective wt := by
  intro c; refine ⟨c • b 0,?_⟩
  simp [wt,b,Pi.smul_apply,smul_eq_mul]
theorem second_surj : Function.Surjective second := by
  intro c
  let x:LinearMap.ker wt:=⟨c • b 1,by simp [wt,b,Pi.smul_apply,smul_eq_mul]⟩
  refine ⟨x,?_⟩
  simp [second,x,b,Pi.smul_apply,smul_eq_mul]
theorem witness_dimensions :
    Module.finrank ℚ S=6 ∧ Module.finrank ℚ ((LinearMap.ker wt) ⧸ S)=1 := by
  have h0:=wt.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr wt_surj,finrank_top] at h0
  have hd:Module.finrank ℚ V=8:=by simp [V,Module.finrank_fintype_fun_eq_card]
  rw [hd] at h0
  have h1:=second.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr second_surj,finrank_top] at h1
  have hq:=S.finrank_quotient_add_finrank
  change Module.finrank ℚ ℚ+Module.finrank ℚ S=Module.finrank ℚ (LinearMap.ker wt) at h1
  rw [Module.finrank_self] at h0 h1
  omega
theorem witness_structure : RankFiveDimThreeOriginal.Conditions m wt (b 0) S := by
  refine ⟨?_,?_,?_,?_,?_,?_,generation,⟨4,le_rfl,rank_five⟩⟩
  · norm_num [wt,b]
  · intro x y; funext i; fin_cases i <;> simp [m_apply,prod] <;> ring
  · intro x y; rfl
  · intro w
    have h0:(w.1.1:V) 0=0:=w.1.2
    have h1:(w.1.1:V) 1=0:=w.2
    let u:=m (b 0) w.1.1
    refine ⟨mkS u ?_ ?_,rfl⟩ <;> simp [u,m_apply,prod,b,h0,h1]
  · intro x y
    have hx:(x.1:V) 0=0:=x.2
    have hy:(y.1:V) 0=0:=y.2
    let u:=m x.1 y.1
    refine ⟨mkS u ?_ ?_,rfl⟩ <;> simp [u,m_apply,prod,hx,hy]
  · intro x y
    have hx0:(x.1.1:V) 0=0:=x.1.2
    have hx1:(x.1.1:V) 1=0:=x.2
    have hy0:(y.1.1:V) 0=0:=y.1.2
    have hy1:(y.1.1:V) 1=0:=y.2
    funext i; fin_cases i <;> simp [m_apply,prod,hx0,hx1,hy0,hy1]

/-- Record noncommuting multiplication by n/e explicitly. -/
theorem noncommuting_control :
    m (b 1) (m (b 0) (b 2))-m (b 0) (m (b 1) (b 2)) = -b 4 := by
  funext i; fin_cases i <;> norm_num [m_apply,prod,b,Pi.sub_apply,Pi.neg_apply]
theorem square_chain : m (b 1) (m (b 1) (m (b 1) (b 1)))=b 7 := by
  funext i; fin_cases i <;> norm_num [m_apply,prod,b]

#print axioms generation
#print axioms exact_rank_five
#print axioms witness_dimensions
#print axioms witness_structure
#print axioms noncommuting_control
#print axioms square_chain
end RankFiveSharpFourWitness
