import MatchAnnZeroUpper
namespace MatchingCount.RankTwo.AnnZero

def OrderedCorrectZero {m : Nat} (hm : 2≤m) (t : OrderedTree m) : Prop :=
  ∀ p, Legal (target (by omega : 0<m)) (some 0) p → (p (orderedEval p t).1).val=0 ∧ p (orderedEval p t).2=target (by omega : 0<m)

theorem ordered_baseline_lower {m : Nat} (hm : 2≤m) (t : OrderedTree m) (h : OrderedCorrectZero hm t) :
    2*m-2 ≤ orderedCost (baseline hm) t := by
  rw [←dropFirst_cost]
  apply baseline_lower hm (dropFirst t)
  intro p hp _
  rw [dropFirst_eval]
  exact (h p hp).2

theorem feasible_path_lower {m : Nat} (hm : 2≤m) (t : Tree m)
    (h : Correct (target (by omega : 0<m)) (some 0) [] t) :
    ∃ p, Legal (target (by omega : 0<m)) (some 0) p ∧ 2*m-2 ≤ actualCost p t :=
  ⟨baseline hm,baseline_legal_zero hm,baseline_lower hm t h⟩

theorem m2_baseline_control (t : Tree 2) (h : Correct (1:Key 2) (some 0) [] t) :
    2 ≤ actualCost (baseline (m:=2) (by decide)) t := by
  exact baseline_lower (m:=2) (by decide) t h
#print axioms baseline_legal_zero
#print axioms insert_legal
#print axioms insert_flip
#print axioms switched_legal
#print axioms switched_flip
#print axioms baseline_lower
#print axioms rank2_ann0_lower
#print axioms feasible_path_lower
#print axioms ordered_baseline_lower
#print axioms min_of_small
#print axioms upper_reduction
#print axioms m2_baseline_control
#check feasible_path_lower
#check upper_reduction
end MatchingCount.RankTwo.AnnZero
