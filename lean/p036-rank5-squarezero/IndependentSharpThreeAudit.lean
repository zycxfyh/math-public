import RankFiveSharpThreeBound
import RankFiveSharpThreeWitness
import RankFiveDimThreeOriginal

noncomputable section
namespace IndependentSharpThreeAudit
open RankFiveSharpThreeWitness RankFiveAmbientRank RankFivePlenaryDegree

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
    Module.finrank ℚ S=3 ∧ Module.finrank ℚ ((LinearMap.ker wt) ⧸ S)=1 := by
  have h0:=wt.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr wt_surj,finrank_top] at h0
  have hd:Module.finrank ℚ V=5:=by simp [V,Module.finrank_fintype_fun_eq_card]
  rw [hd] at h0
  have h1:=second.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr second_surj,finrank_top] at h1
  have hq:=S.finrank_quotient_add_finrank
  change Module.finrank ℚ S=3 ∧ _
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

def literal : V→V:=fun x=>m x x

theorem real_iterate (u:Fin 1→ℚ) (w:Fin 3→ℚ) (k:ℕ) :
    literal^[k] (encode u w)=
      encode ((stepVal recurrence)^[k] (u,w)).1 ((stepVal recurrence)^[k] (u,w)).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact recurrence_real _ _

theorem witness_global_degree :
    ∀k,(∀i,((iterate recurrence k).1 i).totalDegree≤3)∧
       (∀i,((iterate recurrence k).2 i).totalDegree≤3) := by
  apply RankFiveSharpThreeDegree.missing_chain_degree_three
  simp [recurrence]

#check RankFiveSharpThreeObstruction.monogenic_dim_three_square
#check RankFiveSharpThreeBound.monogenic_dim_three_degree
#check exact_rank_five
#check witness_structure
#check witness_dimensions
#print axioms RankFiveSharpThreeObstruction.monogenic_dim_three_square
#print axioms RankFiveSharpThreeBound.monogenic_dim_three_degree
#print axioms exact_rank_five
#print axioms witness_structure
#print axioms witness_dimensions
#print axioms real_iterate
#print axioms actual_degree_three
#print axioms witness_global_degree
end IndependentSharpThreeAudit
