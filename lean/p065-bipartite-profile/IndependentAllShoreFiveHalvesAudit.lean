import ProfileAllShoreProfiles
import IndependentInnerPowerAudit
open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

private lemma fivehalves_f_three (m x : ℝ) : F m 3 x=(x*(m-x))^3 := by
  unfold F g
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

private def innerTieLeft (i : Fin 5) : ℕ :=
  if i.val<2 then 8 else if i.val=2 then 2 else 1
private def innerTieRight (i : Fin 5) : ℕ := complement 8 innerTieLeft i
private def innerTieSingleton (i : Fin 5) : ℕ :=
  if i.val<2 then 8 else if i.val=2 then 4 else 0

private lemma innerTieLeft_feas : feasible 8 20 innerTieLeft := by
  constructor
  · intro i; fin_cases i <;> norm_num [innerTieLeft]
  · norm_num [innerTieLeft,Fin.sum_univ_succ]
private lemma innerTieRight_feas : feasible 8 20 innerTieRight := by
  exact complement_feasible innerTieLeft_feas
private lemma innerTieSingleton_feas : feasible 8 20 innerTieSingleton := by
  constructor
  · intro i; fin_cases i <;> norm_num [innerTieSingleton]
  · norm_num [innerTieSingleton,Fin.sum_univ_succ]

theorem all_shore_inner_tie_exact : minimumValue 3 5 8 20=some (2414:ℝ) := by
  have H := (all_shore_quota_five_halves (k:=5) (m:=8) (a:=20) (p:=3)
    (by decide) (by decide) (by norm_num) (by decide)).1
  norm_num [allShoreScore,generalBalancedScore,fivehalves_f_three] at H
  exact H

theorem all_shore_inner_tie_both_ordinary :
    costOnlyMinimal 8 20 3 innerTieLeft ∧ costOnlyMinimal 8 20 3 innerTieRight ∧
      innerTieLeft≠innerTieRight := by
  have H : cost 8 3 innerTieLeft=(2414:ℝ) := by
    norm_num [cost,innerTieLeft,Fin.sum_univ_succ,fivehalves_f_three]
  have H' : cost 8 3 innerTieRight=(2414:ℝ) := by
    rw [show innerTieRight=complement 8 innerTieLeft by rfl,cost_complement innerTieLeft_feas.1,H]
  refine ⟨(costOnly_minimum_iff (by decide) (by norm_num) innerTieLeft_feas).mpr ?_,
    (costOnly_minimum_iff (by decide) (by norm_num) innerTieRight_feas).mpr ?_,?_⟩
  · rw [H]; exact all_shore_inner_tie_exact
  · rw [H']; exact all_shore_inner_tie_exact
  · intro he
    have h := congrFun he 0
    norm_num [innerTieLeft,innerTieRight,complement] at h

theorem all_shore_inner_tie_actual_graph :
    ∃ q r : Fin 20 ⊕ Fin (5*8-20)→Fin 5,
      balanced 8 q ∧ balanced 8 r ∧ leftCount q=innerTieLeft ∧ leftCount r=innerTieRight ∧
      (∀ w : Fin 20 ⊕ Fin (5*8-20)→Fin 5, balanced 8 w →
        graphCost 3 (completeBipartiteGraph (Fin 20) (Fin (5*8-20))) q≤
          graphCost 3 (completeBipartiteGraph (Fin 20) (Fin (5*8-20))) w ∧
        graphCost 3 (completeBipartiteGraph (Fin 20) (Fin (5*8-20))) r≤
          graphCost 3 (completeBipartiteGraph (Fin 20) (Fin (5*8-20))) w) := by
  obtain ⟨q,hq,hql,_⟩ := quota_balanced innerTieLeft_feas
  obtain ⟨r,hr,hrl,_⟩ := quota_balanced innerTieRight_feas
  have H := all_shore_inner_tie_both_ordinary
  have hqopt := (complete_graph_ordinary_iff (p:=3) hq).mpr (by rw [hql]; exact H.1)
  have hropt := (complete_graph_ordinary_iff (p:=3) hr).mpr (by rw [hrl]; exact H.2.1)
  exact ⟨q,r,hq,hr,hql,hrl,fun w hw=>⟨hqopt w hw,hropt w hw⟩⟩

theorem reject_inner_tie_singleton :
    ¬ costOnlyMinimal 8 20 3 innerTieSingleton := by
  intro H
  have HC : cost 8 3 innerTieSingleton=(4096:ℝ) := by
    norm_num [cost,innerTieSingleton,Fin.sum_univ_succ,fivehalves_f_three]
  have hh := (costOnly_minimum_iff (by decide) (by norm_num) innerTieSingleton_feas).mp H
  rw [HC,all_shore_inner_tie_exact] at hh
  norm_num at hh

/-- The endpoint m=1 is not discarded by an asymptotic positive-cost
assumption. The exact original scalar is zero even at the sharp guard. -/
theorem all_shore_unit_m (k a : ℕ) (hk : 3≤k) (ha : a≤k) :
    minimumValue (5/2) k 1 a=some 0 := by
  have H := (all_shore_quota_five_halves (k:=k) (m:=1) (a:=a) (p:=5/2)
    hk (by decide) (by norm_num) (by simpa using ha)).1
  rw [allShoreScore,if_pos (Nat.mod_one a)] at H
  exact H

theorem sharp_guard_outer_small_exact :
    minimumValue (5/2) 3 4 3=some (F 4 (5/2) 3) := by
  have H := (outer_quota_no_cutoff (k:=3) (m:=4) (a:=3) (p:=5/2)
     (by norm_num) (by decide) (by decide) (by decide)).1
  have he : F 4 (5/2) 3=F 4 (5/2) 1 := by
    have H := symmetry 4 (5/2) 1
    rw [show (4:ℝ)-1=3 by norm_num] at H
    exact H
  have hp : 0≤F 4 (5/2) 1 := by
    unfold F
    exact Real.rpow_nonneg (by norm_num [g]) _
  have HB : F 4 (5/2) 3≤generalBalancedScore (5/2) 4 3 3 := by
    norm_num [generalBalancedScore,he]
    linarith
  change minimumValue (5/2) 3 4 3=some (min (generalBalancedScore (5/2) 4 3 3) (F 4 (5/2) 3)) at H
  rw [min_eq_right HB] at H
  exact H

/-- Reuse the actually qualified lower-exponent adverse theorem, not a
second calculation of its optimum. Only the new claimed profile value
is evaluated by exact arithmetic. -/
theorem reject_unrestricted_two_power_all_shore :
    minimumValue 2 3 9 13≠some (allShoreScore 2 3 9 13) := by
  have he : allShoreScore 2 3 9 13=(392:ℝ) := by
    norm_num [allShoreScore,generalBalancedScore,F,g,Real.rpow_two]
  rw [he]
  exact reject_odd_balanced_p2

#print axioms small_pair_step_five_halves
#print axioms rounded_of_min_unit_range
#print axioms pair_small_ordinary_rounded
#print axioms outer_shape_no_cutoff
#print axioms outer_quota_no_cutoff
#print axioms outer_partitions_no_cutoff
#print axioms slotLift_sum
#print axioms slotLift_cost
#print axioms slotLift_feasible
#print axioms slotLift_residual_feasible
#print axioms ordinary_restrict_pure
#print axioms ordinary_low_split
#print axioms ordinary_low_mass_le_half_of_capacity
#print axioms lifted_rounded_cost
#print axioms ordinary_inner_low_rounded
#print axioms interior_complement_mass
#print axioms ordinary_inner_two_shapes
#print axioms inner_quota_no_cutoff
#print axioms pure_quota_no_cutoff
#print axioms costOnly_flip_iff
#print axioms all_shore_quota_five_halves
#print axioms complete_graph_ordinary_iff
#print axioms all_shore_partitions_five_halves
#print axioms all_shore_inner_tie_exact
#print axioms all_shore_inner_tie_both_ordinary
#print axioms all_shore_inner_tie_actual_graph
#print axioms reject_inner_tie_singleton
#print axioms all_shore_unit_m
#print axioms sharp_guard_outer_small_exact
#print axioms reject_unrestricted_two_power_all_shore
end
end SparsePartition.RealPower
