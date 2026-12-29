import ProfileFiveHalvesSharp
open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

private def sharpAuditQuota (i : Fin 3) : ℕ :=
  if i=0 then 8 else if i=1 then 1 else 3

private lemma sharpAuditQuota_feasible : feasible 8 12 sharpAuditQuota := by
  constructor
  · intro i
    fin_cases i <;> norm_num [sharpAuditQuota]
  · norm_num [sharpAuditQuota,Fin.sum_univ_succ]

theorem sharp_audit_two_exact_counterexample :
    ∃ q : Fin 12 ⊕ Fin (3*8-12)→Fin 3, balanced 8 q ∧
      graphCost 2 (completeBipartiteGraph (Fin 12) (Fin (3*8-12))) q=274 ∧
      allShoreScore 2 3 8 12=288 ∧
      minimumValue 2 3 8 12≠some (allShoreScore 2 3 8 12) := by
  have Hscore : allShoreScore 2 3 8 12=288 := by
    have H := fiveHalves_central_profile (p:=2) (n:=2) (by decide)
    norm_num [F,g,Real.rpow_two] at H
    exact H
  have Hcost : cost 8 2 sharpAuditQuota=274 := by
    norm_num [cost,sharpAuditQuota,Fin.sum_univ_succ,F,g,Real.rpow_two]
  obtain ⟨q,hq,hqx,_⟩ := quota_balanced sharpAuditQuota_feasible
  refine ⟨q,hq,?_,Hscore,?_⟩
  · rw [complete_cost 2 q 8 hq,hqx,Hcost]
  · intro hc
    have hb := outer_value_lower (by decide) (p:=2) (by norm_num) sharpAuditQuota_feasible hc
    rw [Hscore,Hcost] at hb
    norm_num at hb

theorem sharp_audit_one_exact :
    cost 8 1 sharpAuditQuota=22 ∧ allShoreScore 1 3 8 12=24 := by
  constructor
  · norm_num [cost,sharpAuditQuota,Fin.sum_univ_succ,F,g,Real.rpow_one]
  · have H := fiveHalves_central_profile (p:=1) (n:=2) (by decide)
    norm_num [F,g,Real.rpow_one] at H
    exact H

theorem sharp_audit_fixed_two_eventual :
    ∃ N : ℕ, 2≤N ∧ ∀ n≥N,
      minimumValue 2 3 (4*n) (6*n)≠some (allShoreScore 2 3 (4*n) (6*n)) := by
  obtain ⟨N,hN,h⟩ := fiveHalves_fixed_p_eventual_counterexample (p:=2) (by norm_num) (by norm_num)
  exact ⟨N,hN,fun n hn=>by obtain ⟨_,_,_,hc⟩ := h n hn; exact hc⟩

theorem sharp_audit_at_boundary (k m a : ℕ) (hk : 3≤k) (hm : 0<m) (ha : a≤k*m) :
    minimumValue (5/2) k m a=some (allShoreScore (5/2) k m a) :=
  (fiveHalves_uniform_threshold_iff (p:=(5/2:ℝ)) (by norm_num)).mpr le_rfl k m a hk hm ha

theorem sharp_audit_boundary_step_reverses :
    innerStep 8 4 (5/2) 1 < 0 := by
  apply innerStep_high_negative (by decide) _ (by decide)
  norm_num [innerPairCutoff,innerPairA,innerCurveCutoff]

theorem sharp_audit_reject_uniform_at_two :
    ¬ (∀ k m a : ℕ, 3≤k → 0<m → a≤k*m →
      minimumValue 2 k m a=some (allShoreScore 2 k m a)) := by
  intro H
  have HH := (fiveHalves_uniform_threshold_iff (p:=2) (by norm_num)).mp H
  norm_num at HH

#print axioms fiveHalves_ratio_one
#print axioms fiveHalves_log_positive_near_zero
#print axioms fiveHalves_central_step_positive
#print axioms fiveHalvesAdverse_feasible
#print axioms fiveHalves_central_profile
#print axioms fiveHalves_fixed_p_eventual_counterexample
#print axioms fiveHalves_uniform_threshold_iff
#print axioms sharp_audit_two_exact_counterexample
#print axioms sharp_audit_one_exact
#print axioms sharp_audit_fixed_two_eventual
#print axioms sharp_audit_at_boundary
#print axioms sharp_audit_boundary_step_reverses
#print axioms sharp_audit_reject_uniform_at_two
end
end SparsePartition.RealPower
