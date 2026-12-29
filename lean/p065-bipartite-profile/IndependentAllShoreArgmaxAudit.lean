import ProfileAllShoreArgmax
import IndependentAllShoreFiveHalvesAudit
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

private lemma newArgmax_cube (m x : ℝ) : F m 3 x=(x*(m-x))^3 := by
  unfold F g
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]

private def argmaxJ5 (r : ℕ) : ℕ := if r=0 then 5 else 4

private lemma argmaxJ5_cross (r : ℕ) (hr : r<5/2) :
    shoreBlockCross 3 5 8 r (argmaxJ5 r) := by
  have he : r=0 ∨ r=1 := by omega
  rcases he with rfl|rfl
  all_goals
    apply shoreBlock_cross_of_adjacent (by decide) (by norm_num) (by decide)
    all_goals norm_num [argmaxJ5,shoreBlockLo,shoreBlockA,shoreBlockD,
      generalBalancedScore,newArgmax_cube]

private lemma argmaxJ5_candidates :
    shoreCandidates 5 8 argmaxJ5=({5,6,12,13,20}:Finset ℕ) := by
  classical
  ext a
  constructor
  · intro ha
    unfold shoreCandidates at ha
    rcases Finset.mem_union.mp ha with hb|hb
    · unfold shoreCandidateBase at hb
      obtain ⟨⟨r,q⟩,_,rfl⟩ := Finset.mem_image.mp hb
      fin_cases r <;> cases q <;> norm_num [argmaxJ5]
    · norm_num at hb
      subst a
      norm_num
  · intro ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · simpa [argmaxJ5] using (shoreCandidate_pair (k:=5) (m:=8) argmaxJ5 (by decide : 0<5/2)).1
    · simpa [argmaxJ5] using (shoreCandidate_pair (k:=5) (m:=8) argmaxJ5 (by decide : 0<5/2)).2
    · simpa [argmaxJ5] using (shoreCandidate_pair (k:=5) (m:=8) argmaxJ5 (by decide : 1<5/2)).1
    · simpa [argmaxJ5] using (shoreCandidate_pair (k:=5) (m:=8) argmaxJ5 (by decide : 1<5/2)).2
    · simpa using shoreCandidate_center (k:=5) (m:=8) argmaxJ5 (by decide)

private lemma argmaxJ5_center_value : allShoreScore 3 5 8 20=2414 :=
  Option.some.inj ((all_shore_quota_five_halves (k:=5) (m:=8) (a:=20) (p:=3)
    (by decide) (by decide) (by norm_num) (by decide)).1.symm.trans all_shore_inner_tie_exact)

private lemma argmaxJ5_value (a : ℕ) (ha : a∈shoreCandidates 5 8 argmaxJ5) :
    allShoreScore 3 5 8 a≤2414 ∧
      (allShoreScore 3 5 8 a=2414 → a=20) := by
  rw [argmaxJ5_candidates] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · norm_num [allShoreScore,generalOuterScore,generalBalancedScore,newArgmax_cube]
  · norm_num [allShoreScore,generalOuterScore,generalBalancedScore,newArgmax_cube]
  · norm_num [allShoreScore,generalOuterScore,generalBalancedScore,newArgmax_cube]
  · norm_num [allShoreScore,generalOuterScore,generalBalancedScore,newArgmax_cube]
  · rw [argmaxJ5_center_value]; simp

/-- New global control: the exact maximum is the central block, rather
than the outer or first proper interior crossing. The previously
verified fixed-shore value2414 is consumed, not recomputed. -/
theorem allShore_audit_five_eight_global :
    maximumValue 3 5 8=some (2414:ℝ) ∧
      ∀ a≤40,minimumValue 3 5 8 a=some (2414:ℝ) ↔ a=20 := by
  obtain ⟨c,H⟩ := shoreArgmax_from_cross (j:=argmaxJ5) (p:=3) (k:=5) (m:=8)
    (by decide) (by decide) (by norm_num) argmaxJ5_cross
  have hC20 : 20∈shoreCandidates 5 8 argmaxJ5 := by rw [argmaxJ5_candidates]; simp
  have hcL := H.upper 20 hC20
  rw [argmaxJ5_center_value] at hcL
  obtain ⟨w,hw,hcW⟩ := H.attained
  have hcU := (argmaxJ5_value w hw).1
  rw [hcW] at hcU
  have he : c=2414 := le_antisymm hcU hcL
  rw [he] at H
  refine ⟨H.optimum,?_⟩
  intro a ha
  have HH := H.shore_iff a (by simpa using ha)
  constructor
  · intro h
    obtain ⟨hm,hv⟩ := HH.mp h
    have hmin := (argmaxJ5_value _ hm).2 hv
    change min a (40-a)=20 at hmin
    omega
  · intro h; subst a
    exact HH.mpr (by simpa using And.intro hC20 argmaxJ5_center_value)

/-- Reject a tempting universal two-block reduction at finite size. -/
theorem reject_allShore_only_outer_or_first_inner :
    ∀ a∈({5,6,12,13}:Finset ℕ), allShoreScore 3 5 8 a < 2414 := by
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;>
    norm_num [allShoreScore,generalOuterScore,generalBalancedScore,newArgmax_cube]

/-- Odd midpoint: last B_2 step can be an equality, refuting a falsely
strict propagation across the full [0,m] range. -/
theorem allShore_audit_odd_last_step {p : ℝ} (hp : 1≤p) :
    generalBalancedScore p 3 2 2=generalBalancedScore p 3 2 3 := by
  have H : F 3 p 2=F 3 p 1 := by
    have h := symmetry 3 p 1
    norm_num at h
    exact h
  norm_num [generalBalancedScore,zero_cost hp,H]
  <;> ring

lemma sizeTwo_shore_score {p : ℝ} {k a : ℕ} (hk : 3≤k)
    (hp : (5:ℝ)/2≤p) (ha : a≤k*2) :
    allShoreScore p k 2 a=if a%2=0 then 0 else 1 := by
  have hp1 : 1≤p := by linarith
  have hf : F 2 p 1=1 := by norm_num [F,g,Real.one_rpow]
  unfold allShoreScore
  by_cases h0 : a%2=0
  · simp [h0]
  simp only [if_neg h0]
  have hb : a%2=1 := by omega
  by_cases hL : a≤2
  · rw [if_pos hL,show a=1 by omega]
    simp [generalOuterScore,allShore_B_one hp1 (by omega : 2≤k),hf]
  rw [if_neg hL]
  by_cases hR : k*2-a≤2
  · rw [if_pos hR,show k*2-a=1 by omega]
    simp [generalOuterScore,allShore_B_one hp1 (by omega : 2≤k),hf]
  rw [if_neg hR,hb]
  have ht : 2≤k-a/2 := by omega
  have hs : 2≤a/2+1 := by omega
  norm_num [allShore_B_one hp1 ht,allShore_B_one hp1 hs,hf]

/-- Many different maximizing shores in the degenerate integer width
m=2: every odd shore is optimal, every pure even shore is not. -/
theorem allShore_audit_two_many_ties {p : ℝ} {k : ℕ} (hk : 3≤k)
    (hp : (5:ℝ)/2≤p) :
    maximumValue p k 2=some 1 ∧
      ∀ a≤k*2,minimumValue p k 2 a=some 1 ↔ a%2=1 := by
  obtain ⟨c,H⟩ := (all_shore_global_argmax hk (by decide : 2≤2) hp).2.1
  obtain ⟨w,hw,he⟩ := H.attained
  have hw' : w≤k*2 := by have Hh:=H.half w hw; omega
  rw [sizeTwo_shore_score hk hp hw'] at he
  have hc : c=1 := by
    split_ifs at he with h
    · have Hpos := H.positive
      linarith
    · exact he.symm
  rw [hc] at H
  refine ⟨H.optimum,?_⟩
  intro a ha
  rw [(all_shore_quota_five_halves hk (by decide : 0<2) hp ha).1,
    sizeTwo_shore_score hk hp ha]
  by_cases h : a%2=0
  · simp [h] <;> omega
  · have H : a%2=1 := by omega
    simp [h,H]

#print axioms all_shore_global_argmax
#print axioms shoreArgmax_original_graph
#print axioms shoreArgmax_unit_m
#print axioms shoreSearchTotal_comparison_bound
#print axioms allShore_audit_five_eight_global
#print axioms reject_allShore_only_outer_or_first_inner
#print axioms allShore_audit_odd_last_step
#print axioms sizeTwo_shore_score
#print axioms allShore_audit_two_many_ties
end
end SparsePartition.RealPower
