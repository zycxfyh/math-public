import ProfileAllOrdinaryRows
import ProfileRealPowerInteger

open scoped BigOperators
open SparsePartition
namespace SparsePartition.RealPower
noncomputable section

def ordinaryTieBalanced (_ : Fin 4) : ℕ := 1
def ordinaryTieSingleton (i : Fin 4) : ℕ := if i=0 then 4 else 0
def ordinaryGap (i : Fin 4) : ℕ := if i=1 ∨ i=2 then 2 else 0

private lemma ordinaryTie_min : minimumValue (2:ℝ) 4 7 4=some (144:ℝ) := by
  have h : minimumNat 2 4 7 4=some 144 := by decide
  have he := minimumNat_cast 2 4 7 4 (by decide)
  rw [h] at he
  change minimumValue (2:ℝ) 4 7 4=some (144:ℝ) at he
  exact he

private lemma tieBalanced_feasible : feasible 7 4 ordinaryTieBalanced := by
  constructor
  · intro i; norm_num [ordinaryTieBalanced]
  · norm_num [ordinaryTieBalanced]
private lemma tieSingleton_feasible : feasible 7 4 ordinaryTieSingleton := by
  constructor
  · intro i; fin_cases i <;> norm_num [ordinaryTieSingleton]
  · norm_num [ordinaryTieSingleton,Fin.sum_univ_succ]

private lemma tieBalanced_row : RealizesOrdinaryRow 7 4 ordinaryTieBalanced 1 1 0 := by
  classical
  refine ⟨by decide,?_,0,?_,rfl,?_,?_,?_⟩
  · intro i; right; norm_num [ordinaryTieBalanced]
  · simp [mem_lowSet,ordinaryTieBalanced]
  · simp [lowSet,ordinaryTieBalanced]
  · intro i _; exact Or.inl rfl
  · simp [lowSet,ordinaryTieBalanced]

private lemma tieSingleton_compl_row :
    RealizesOrdinaryRow 7 24 (complement 7 ordinaryTieSingleton) 3 0 0 := by
  classical
  have hset : lowSet 7 (complement 7 ordinaryTieSingleton)={0} := by
    ext i
    fin_cases i <;> norm_num [mem_lowSet,complement,ordinaryTieSingleton]
  refine ⟨by decide,?_,0,?_,by norm_num [complement,ordinaryTieSingleton],?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [complement,ordinaryTieSingleton]
  · simp [hset]
  · simp [hset]
  · intro i hi; simp [hset] at hi
  · simp [hset]

private lemma ordinaryTie_rowCost_balanced : rowCost (2:ℝ) 4 7 4 1 1 0=144 := by
  have h : rowCostNat 2 4 7 4 1 1 0=144 := by decide
  have he := rowCostNat_cast (p:=2) (k:=4) (m:=7) (a:=4) (z:=1) (d:=1) (e:=0)
    (by decide) (by decide)
  rw [h] at he
  exact he.symm
private lemma ordinaryTie_rowCost_singleton : rowCost (2:ℝ) 4 7 24 3 0 0=144 := by
  have h : rowCostNat 2 4 7 24 3 0 0=144 := by decide
  have he := rowCostNat_cast (p:=2) (k:=4) (m:=7) (a:=24) (z:=3) (d:=0) (e:=0)
    (by decide) (by decide)
  rw [h] at he
  exact he.symm

theorem actual_ordinary_tie_balanced : costOnlyMinimal 7 4 2 ordinaryTieBalanced :=
  (costOnly_all_rows_iff (by decide) (by norm_num) tieBalanced_feasible).mpr
    ⟨144,ordinaryTie_min,Or.inl (Or.inr ⟨1,1,0,tieBalanced_row,ordinaryTie_rowCost_balanced.symm⟩)⟩
theorem actual_ordinary_tie_singleton : costOnlyMinimal 7 4 2 ordinaryTieSingleton := by
  apply (costOnly_all_rows_iff (by decide) (by norm_num) tieSingleton_feasible).mpr
  refine ⟨144,ordinaryTie_min,Or.inr (Or.inr ⟨3,0,0,?_,?_⟩)⟩
  · exact tieSingleton_compl_row
  · exact ordinaryTie_rowCost_singleton.symm

theorem actual_ordinary_tie_not_lex : ¬minimal 7 4 2 ordinaryTieBalanced := by
  intro h
  have he := le_antisymm (actual_ordinary_tie_singleton.2 _ tieBalanced_feasible)
    (actual_ordinary_tie_balanced.2 _ tieSingleton_feasible)
  have hs := h.2.2 _ tieSingleton_feasible he
  norm_num [squares,ordinaryTieBalanced,ordinaryTieSingleton,Fin.sum_univ_succ] at hs

/-- Non-optimal actual vector with two distant residual tail coordinates.
    Rejection is uniform in the legitimate real exponent, not a finite test. -/
theorem reject_ordinary_gap {p : ℝ} (hp : 1≤p) :
    ¬costOnlyMinimal 7 4 p ordinaryGap := by
  intro h
  have hl : lowForm 7 ordinaryGap := by
    intro i; fin_cases i <;> norm_num [ordinaryGap]
  have hmax : ∀ i∈lowSet 7 ordinaryGap, ordinaryGap i≤ordinaryGap 1 := by
    intro i _; fin_cases i <;> norm_num [ordinaryGap]
  have hh := costOnly_low_tail_after_max (j:=1) (i:=0) (l:=2)
    (by decide) hp h hl (by norm_num [mem_lowSet,ordinaryGap])
    (by norm_num [Finset.mem_erase,mem_lowSet,ordinaryGap])
    (by norm_num [Finset.mem_erase,mem_lowSet,ordinaryGap]) hmax
  norm_num [ordinaryGap] at hh

#check complete_all_minimizing_partitions
#print axioms Q_strict_anti
#print axioms first_strict_drop_propagates
#print axioms delta_strict_drop_propagates
#print axioms ordinary_forbid_three_low
#print axioms costOnly_low_tail_after_max
#print axioms costOnly_one_exception_low
#print axioms realizesOrdinaryRow_cost
#print axioms ordinaryLowRowAtCost_value
#print axioms ordinary_low_row_of_costOnly
#print axioms costOnly_all_rows_iff
#print axioms complete_all_minimizing_partitions
#print axioms actual_ordinary_tie_balanced
#print axioms actual_ordinary_tie_singleton
#print axioms actual_ordinary_tie_not_lex
#print axioms reject_ordinary_gap

end
end SparsePartition.RealPower
