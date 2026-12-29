import ProfileOuterSymmetric
open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

private lemma f_three (m x : ℝ) : F m 3 x=(x*(m-x))^3 := by
  unfold F g
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
private lemma d_three (m x : ℝ) : D m 3 x=(m-2*x)*3*(x*(m-x))^2 := by
  unfold D g
  rw [show (3:ℝ)-1=(2:ℕ) by norm_num,Real.rpow_natCast]

private theorem audit_gate8 {a : ℕ} (ha : a≤31) :
    minimumValue 3 8 31 a=some (generalOuterScore 3 8 31 a) ∧
      ∀ x : Fin 8→ℕ, feasible 31 a x →
        (costOnlyMinimal 31 a 3 x ↔
          (outerRoundedShape a x ∧ generalBalancedScore 3 31 8 a≤F 31 3 a) ∨
          (outerSingletonShape a x ∧ F 31 3 a≤generalBalancedScore 3 31 8 a)) := by
  apply outer_all_quota_cutoff (v:=1/10) (h:=1/4) (q:=3) (by norm_num)
    (by norm_num) (by norm_num) ha <;>
    norm_num [quarter,half,tangent,f_three,d_three,generalBalancedScore]

private theorem audit_gate4 {a : ℕ} (ha : a≤28) :
    minimumValue 3 4 28 a=some (generalOuterScore 3 4 28 a) ∧
      ∀ x : Fin 4→ℕ, feasible 28 a x →
        (costOnlyMinimal 28 a 3 x ↔
          (outerRoundedShape a x ∧ generalBalancedScore 3 28 4 a≤F 28 3 a) ∨
          (outerSingletonShape a x ∧ F 28 3 a≤generalBalancedScore 3 28 4 a)) := by
  apply outer_all_quota_cutoff (v:=9/50) (h:=2/5) (q:=5) (by norm_num)
    (by norm_num) (by norm_num) ha <;>
    norm_num [quarter,half,tangent,f_three,d_three,generalBalancedScore]

def outerTieBalanced (_ : Fin 8) : ℕ := 3
def outerTieSingleton (i : Fin 8) : ℕ := if i=0 then 24 else 0
def outerBeyond (i : Fin 4) : ℕ := if i=0 then 21 else 0
def outerBeyondNegative (i : Fin 4) : ℕ := if i=3 then 0 else 7
def outerFull (i : Fin 4) : ℕ := if i=0 then 28 else 0

private lemma tieB_feas : feasible 31 24 outerTieBalanced := by
  constructor
  · intro i; norm_num [outerTieBalanced]
  · norm_num [outerTieBalanced]
private lemma tieS_feas : feasible 31 24 outerTieSingleton := by
  constructor
  · intro i; fin_cases i <;> norm_num [outerTieSingleton]
  · norm_num [outerTieSingleton,Fin.sum_univ_succ]

theorem actual_outer_tie_value :
    minimumValue 3 8 31 24=some (4741632:ℝ) := by
  have H := (audit_gate8 (a:=24) (by decide)).1
  norm_num [generalOuterScore,generalBalancedScore,f_three] at H
  exact H

theorem actual_outer_tie_two_forms :
    costOnlyMinimal 31 24 3 outerTieBalanced ∧
    costOnlyMinimal 31 24 3 outerTieSingleton ∧
    ¬outerSingletonShape 24 outerTieBalanced ∧
    ¬outerRoundedShape 24 outerTieSingleton := by
  obtain ⟨_,H⟩ := audit_gate8 (a:=24) (by decide)
  refine ⟨(H _ tieB_feas).mpr (Or.inl ⟨?_,?_⟩),
    (H _ tieS_feas).mpr (Or.inr ⟨?_,?_⟩),?_,?_⟩
  · intro i; exact Or.inl rfl
  · norm_num [generalBalancedScore,f_three]
  · exact ⟨0,by norm_num [outerTieSingleton],
      fun i hi=>by simp [outerTieSingleton,hi]⟩
  · norm_num [generalBalancedScore,f_three]
  · rintro ⟨j,hj,_⟩; norm_num [outerTieBalanced] at hj
  · intro h; have H := h 0; norm_num [outerTieSingleton] at H

theorem actual_outer_tie_two_original_graph_partitions :
    ∃ q r : Fin 24 ⊕ Fin (8*31-24)→Fin 8,
      balanced 31 q ∧ balanced 31 r ∧
      leftCount q=outerTieBalanced ∧ leftCount r=outerTieSingleton ∧
      (∀ w : Fin 24 ⊕ Fin (8*31-24)→Fin 8, balanced 31 w →
        graphCost 3 (completeBipartiteGraph (Fin 24) (Fin (8*31-24))) q≤
          graphCost 3 (completeBipartiteGraph (Fin 24) (Fin (8*31-24))) w ∧
        graphCost 3 (completeBipartiteGraph (Fin 24) (Fin (8*31-24))) r≤
          graphCost 3 (completeBipartiteGraph (Fin 24) (Fin (8*31-24))) w) := by
  obtain ⟨q,hq,hqb,_⟩ := quota_balanced tieB_feas
  obtain ⟨r,hr,hrs,_⟩ := quota_balanced tieS_feas
  refine ⟨q,r,hq,hr,hqb,hrs,?_⟩
  intro w hw
  have hwf : feasible 31 24 (leftCount w) := by simpa using (complete_quota w 31 hw).1
  rw [complete_cost 3 q 31 hq,complete_cost 3 r 31 hr,complete_cost 3 w 31 hw,hqb,hrs]
  exact ⟨actual_outer_tie_two_forms.1.2 _ hwf,actual_outer_tie_two_forms.2.1.2 _ hwf⟩

theorem actual_outer_beyond_singleton :
    minimumValue 3 4 28 21=some (3176523:ℝ) ∧ costOnlyMinimal 28 21 3 outerBeyond := by
  obtain ⟨hv,H⟩ := audit_gate4 (a:=21) (by decide)
  refine ⟨?_,(H _ ?_).mpr (Or.inr ⟨?_,?_⟩)⟩
  · norm_num [generalOuterScore,generalBalancedScore,f_three] at hv
    exact hv
  · constructor
    · intro i; fin_cases i <;> norm_num [outerBeyond]
    · norm_num [outerBeyond,Fin.sum_univ_succ]
  · exact ⟨0,by norm_num [outerBeyond],fun i hi=>by simp [outerBeyond,hi]⟩
  · norm_num [generalBalancedScore,f_three]

theorem reject_outer_beyond_primary :
    ¬costOnlyMinimal 28 21 3 outerBeyondNegative := by
  have hf : feasible 28 21 outerBeyondNegative := by
    constructor
    · intro i; fin_cases i <;> norm_num [outerBeyondNegative]
    · norm_num [outerBeyondNegative,Fin.sum_univ_succ]
  intro H
  rcases ((audit_gate4 (a:=21) (by decide)).2 _ hf).mp H with ⟨hr,_⟩|⟨hs,_⟩
  · have H := hr 3; norm_num [outerBeyondNegative] at H
  · obtain ⟨j,hj,_⟩ := hs; fin_cases j <;> norm_num [outerBeyondNegative] at hj

theorem actual_outer_endpoint_full :
    minimumValue 3 4 28 28=some 0 ∧ costOnlyMinimal 28 28 3 outerFull := by
  obtain ⟨hv,H⟩ := audit_gate4 (a:=28) (by decide)
  refine ⟨?_,(H _ ?_).mpr (Or.inr ⟨?_,?_⟩)⟩
  · norm_num [generalOuterScore,generalBalancedScore,f_three] at hv
    exact hv
  · constructor
    · intro i; fin_cases i <;> norm_num [outerFull]
    · norm_num [outerFull,Fin.sum_univ_succ]
  · exact ⟨0,by norm_num [outerFull],fun i hi=>by simp [outerFull,hi]⟩
  · norm_num [generalBalancedScore,f_three]

#check outer_all_partitions_both_eventual
#print axioms outer_DD_quarter_pos
#print axioms outer_D_strict_quarter
#print axioms outer_tangent_left_strict
#print axioms outer_secant_support_strict
#print axioms outer_trim_cost_strict
#print axioms outer_value_lower
#print axioms outer_no_primary_beyond
#print axioms outer_rounded_of_affine
#print axioms outer_rounded_cost
#print axioms outer_graph_all_iff_of_quota
#print axioms outer_strict_grid
#print axioms outer_primary_rounded
#print axioms outer_singleton_cost
#print axioms outer_complement_singleton
#print axioms outer_full_singleton
#print axioms outer_all_quota_cutoff
#print axioms outer_all_ordinary_eventual
#print axioms outer_all_partitions_eventual
#print axioms outer_all_ordinary_both_eventual
#print axioms outer_all_partitions_both_eventual
#print axioms actual_outer_tie_value
#print axioms actual_outer_tie_two_forms
#print axioms actual_outer_tie_two_original_graph_partitions
#print axioms actual_outer_beyond_singleton
#print axioms reject_outer_beyond_primary
#print axioms actual_outer_endpoint_full
end
end SparsePartition.RealPower
