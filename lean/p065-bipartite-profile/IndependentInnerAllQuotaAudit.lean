import ProfileInnerAllQuotas
import IndependentInnerPowerAudit

open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- At the degenerate inner shore b=0, all minimizers are pure. -/
theorem inner_pure_all_quota {m : ℕ} {p : ℝ} {x : Fin 3→ℕ}
    (hm : 0<m) (hp : 1≤p) (hf : feasible m m x) :
    costOnlyMinimal m m p x ↔ ∀ i, x i=0 ∨ x i=m := by
  have HM := costOnly_minimum_iff hm hp hf
  have hzero := inner_pure_minimum hm hp
  constructor
  · intro h i
    have hz := Option.some.inj (hzero.symm.trans (HM.mp h))
    by_contra! hn
    have hfpos : 0<F m p (x i) := by
      unfold F g
      apply Real.rpow_pos_of_pos
      exact mul_pos (by exact_mod_cast (show 0<x i by omega))
        (sub_pos.mpr (by exact_mod_cast (show x i<m by have := hf.1 i; omega)))
    have hnon (j : Fin 3) : 0≤F m p (x j) := by
      unfold F g
      exact Real.rpow_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.mpr (by exact_mod_cast hf.1 j))) _
    have H : (∑ j : Fin 3,(0:ℝ)) < cost m p x := by
      unfold cost
      exact Finset.sum_lt_sum (fun j _=>hnon j) ⟨i,Finset.mem_univ i,hfpos⟩
    simp [←hz] at H
  · intro h
    have he : cost m p x=0 := by
      unfold cost
      apply Finset.sum_eq_zero
      intro i _
      rcases h i with h'|h'
      · rw [h',Nat.cast_zero,zero_cost hp]
      · rw [h',full_cost m hp]
    apply HM.mpr
    simpa only [he] using hzero

def oddGood (i : Fin 3) : ℕ := if i=0 then 17 else if i=1 then 3 else 5
def oddBadBalanced (i : Fin 3) : ℕ := if i=0 then 17 else 4
def oddBadComplement (i : Fin 3) : ℕ := if i=0 then 0 else if i=1 then 14 else 11

private lemma oddGood_feasible : feasible 17 25 oddGood := by
  constructor
  · intro i; fin_cases i <;> norm_num [oddGood]
  · norm_num [oddGood,Fin.sum_univ_three]

private lemma oddBadBalanced_feasible : feasible 17 25 oddBadBalanced := by
  constructor
  · intro i; fin_cases i <;> norm_num [oddBadBalanced]
  · norm_num [oddBadBalanced,Fin.sum_univ_three]

private lemma oddBadComplement_feasible : feasible 17 25 oddBadComplement := by
  constructor
  · intro i; fin_cases i <;> norm_num [oddBadComplement]
  · norm_num [oddBadComplement,Fin.sum_univ_three]

theorem actual_odd_good_quota : costOnlyMinimal 17 25 (9/4) oddGood := by
  have HM : (2*8:ℕ)≤17 := by decide
  have hS : innerQuotaShape 17 8 3 oddGood := by
    norm_num [innerQuotaShape,oddGood]
  have ht := (inner_minimum_iff (m:=17) (b:=8) (z:=3) (p:=9/4)
    (by decide) HM (by norm_num) (by decide)).mp
    ((inner_odd_native_unique_interior (z:=3) (by decide)).mpr rfl)
  exact (inner_all_quota_iff (m:=17) (b:=8) (p:=9/4) (x:=oddGood)
    (by decide) HM (by norm_num) oddGood_feasible).mpr
    ⟨3,by decide,ht,Or.inl hS⟩

theorem reject_odd_balanced_quota : ¬costOnlyMinimal 17 25 (9/4) oddBadBalanced := by
  intro H
  have HM : (2*8:ℕ)≤17 := by decide
  obtain ⟨z,hz,ht,hs|⟨hc,_⟩⟩ := (inner_all_quota_iff (m:=17) (b:=8)
    (p:=9/4) (x:=oddBadBalanced) (by decide) HM (by norm_num) oddBadBalanced_feasible).mp H
  · have he := (inner_minimum_iff (m:=17) (b:=8) (z:=z) (p:=9/4)
      (by decide) HM (by norm_num) hz).mpr ht
    have hz3 := (inner_odd_native_unique_interior hz).mp he
    subst z
    norm_num [innerQuotaShape,oddBadBalanced] at hs
  · omega

theorem reject_odd_complement_quota : ¬costOnlyMinimal 17 25 (9/4) oddBadComplement := by
  intro H
  have HM : (2*8:ℕ)≤17 := by decide
  obtain ⟨z,hz,ht,hs|⟨hc,_⟩⟩ := (inner_all_quota_iff (m:=17) (b:=8)
    (p:=9/4) (x:=oddBadComplement) (by decide) HM (by norm_num) oddBadComplement_feasible).mp H
  · norm_num [innerQuotaShape,oddBadComplement] at hs
  · omega

def evenTieP : ℝ := innerThreshold 4 2 (by decide) (⟨0,by decide⟩ : Fin (2/2))
def evenTieA (i : Fin 3) : ℕ := if i=0 then 4 else if i=1 then 0 else 2
def evenTieB (i : Fin 3) : ℕ := if i=0 then 4 else 1
def evenTieComp (i : Fin 3) : ℕ := if i=0 then 0 else 3

private lemma evenTie_hp : 1≤evenTieP :=
  (innerThreshold_spec 4 2 (by decide) (⟨0,by decide⟩ : Fin (2/2))).1.le

private lemma evenTieA_feasible : feasible 4 6 evenTieA := by
  constructor
  · intro i; fin_cases i <;> norm_num [evenTieA]
  · norm_num [evenTieA,Fin.sum_univ_three]

private lemma evenTieB_feasible : feasible 4 6 evenTieB := by
  constructor
  · intro i; fin_cases i <;> norm_num [evenTieB]
  · norm_num [evenTieB,Fin.sum_univ_three]

private lemma evenTieComp_feasible : feasible 4 6 evenTieComp := by
  constructor
  · intro i; fin_cases i <;> norm_num [evenTieComp]
  · norm_num [evenTieComp,Fin.sum_univ_three]

theorem actual_even_tie_A : costOnlyMinimal 4 6 evenTieP evenTieA := by
  have HM : (2*2:ℕ)≤4 := by decide
  have ht : innerThresholdCondition 4 2 HM evenTieP 0 :=
    (inner_threshold_two_slots 4 2 HM (⟨0,by decide⟩ : Fin (2/2)) (z:=0) (by decide)).mpr
      (Or.inl rfl)
  exact (inner_all_quota_iff (m:=4) (b:=2) (p:=evenTieP) (x:=evenTieA)
    (by decide) HM evenTie_hp evenTieA_feasible).mpr
    ⟨0,by decide,ht,Or.inl (by norm_num [innerQuotaShape,evenTieA])⟩

theorem actual_even_tie_B : costOnlyMinimal 4 6 evenTieP evenTieB := by
  have HM : (2*2:ℕ)≤4 := by decide
  have ht : innerThresholdCondition 4 2 HM evenTieP 1 :=
    (inner_threshold_two_slots 4 2 HM (⟨0,by decide⟩ : Fin (2/2)) (z:=1) (by decide)).mpr
      (Or.inr rfl)
  exact (inner_all_quota_iff (m:=4) (b:=2) (p:=evenTieP) (x:=evenTieB)
    (by decide) HM evenTie_hp evenTieB_feasible).mpr
    ⟨1,by decide,ht,Or.inl (by norm_num [innerQuotaShape,evenTieB])⟩

theorem actual_even_tie_complement : costOnlyMinimal 4 6 evenTieP evenTieComp := by
  have HM : (2*2:ℕ)≤4 := by decide
  have ht : innerThresholdCondition 4 2 HM evenTieP 1 :=
    (inner_threshold_two_slots 4 2 HM (⟨0,by decide⟩ : Fin (2/2)) (z:=1) (by decide)).mpr
      (Or.inr rfl)
  exact (inner_all_quota_iff (m:=4) (b:=2) (p:=evenTieP) (x:=evenTieComp)
    (by decide) HM evenTie_hp evenTieComp_feasible).mpr
    ⟨1,by decide,ht,Or.inr ⟨rfl,by norm_num [innerQuotaShape,complement,evenTieComp]⟩⟩

/-- Critical negative control: the old squares-maximal model cannot be
substituted for the actual ordinary cost-minimum in the new statement. -/
theorem reject_even_tie_lex_assumption : ¬minimal 4 6 evenTieP evenTieB := by
  intro hl
  have he := le_antisymm (actual_even_tie_A.2 _ evenTieB_feasible)
    (actual_even_tie_B.2 _ evenTieA_feasible)
  have H := hl.2.2 _ evenTieA_feasible he
  norm_num [squares,Fin.sum_univ_three,evenTieA,evenTieB] at H

#print axioms costOnly_pair
#print axioms costOnly_complement
#print axioms costOnly_forbid_low_high
#print axioms costOnly_low_orientation
#print axioms costOnly_residual_mass_lt
#print axioms costOnly_full_count
#print axioms costOnly_minimum_iff
#print axioms innerQuotaShape_cost
#print axioms inner_low_shape
#print axioms inner_all_quota_iff
#print axioms inner_all_original_partitions
#print axioms inner_pure_all_quota
#print axioms actual_odd_good_quota
#print axioms reject_odd_balanced_quota
#print axioms reject_odd_complement_quota
#print axioms actual_even_tie_A
#print axioms actual_even_tie_B
#print axioms actual_even_tie_complement
#print axioms reject_even_tie_lex_assumption
#check inner_all_original_partitions
end
end SparsePartition.RealPower
