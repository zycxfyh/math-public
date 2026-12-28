import MatchExactOrderedCore
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

def liftOrderedSmall {m : Nat} (rep : Fin m → Key m) : SmallOrdered m → OrderedTree m
  | .leaf a b => .leaf (rep a) (rep b)
  | .ask a b y n => .ask (rep a) (rep b) (liftOrderedSmall rep y) (liftOrderedSmall rep n)

def orderedScanPairs {m : Nat} (rep : Fin m → Key m) (t : SmallOrdered m) : List (Fin m) → OrderedTree m
  | [] => liftOrderedSmall rep t
  | j::rest => .ask (left j) (right j) (orderedScanPairs (Function.update rep j (left j)) t rest) (orderedScanPairs (Function.update rep j (right j)) t rest)

theorem lift_ordered_eval {m : Nat} (p : Order m) (rep : Fin m → Key m) (t : SmallOrdered m) :
    orderedEval p (liftOrderedSmall rep t) = (rep (orderedSmallEval (p∘rep) t).1,rep (orderedSmallEval (p∘rep) t).2) := by
  induction t with
  | leaf a b => rfl
  | ask a b y n iy inn => by_cases h:p (rep a)<p (rep b) <;> simp [liftOrderedSmall,orderedEval,orderedSmallEval,Function.comp_def,h,iy,inn]

theorem drop_lift_ordered {m : Nat} (rep : Fin m → Key m) (t : SmallOrdered m) :
    dropFirst (liftOrderedSmall rep t)=liftSmall rep (smallProject false t) := by
  induction t <;> simp_all [dropFirst,liftOrderedSmall,liftSmall,smallProject]

theorem drop_ordered_scan {m : Nat} (rep : Fin m → Key m) (t : SmallOrdered m) (xs : List (Fin m)) :
    dropFirst (orderedScanPairs rep t xs)=scanPairs rep (smallProject false t) xs := by
  induction xs generalizing rep with
  | nil => exact drop_lift_ordered _ _
  | cons j rest ih => simp [orderedScanPairs,dropFirst,scanPairs,ih]

theorem ordered_scan_eval {m : Nat} (p : Order m) (rep : Fin m → Key m) (t : SmallOrdered m) (xs : List (Fin m)) :
    orderedEval p (orderedScanPairs rep t xs)=orderedEval p (liftOrderedSmall (scanRep p rep xs) t) := by
  induction xs generalizing rep with
  | nil => rfl
  | cons j rest ih => by_cases h:p (left j)<p (right j) <;> simp [orderedScanPairs,scanRep,chooseMin,orderedEval,h,ih]

def OrderedCorrectZero {m : Nat} (hm : 2≤m) (t : OrderedTree m) : Prop :=
    ∀ p, Legal (target (by omega : 0<m)) (some 0) p →
      (p (orderedEval p t).1).val=0 ∧ p (orderedEval p t).2=target (by omega : 0<m)

theorem ordered_upper_reduction {m : Nat} (hm : 2≤m) (t : SmallOrdered m) (ht : SmallOrderedCorrect hm t) :
    ∃ T : OrderedTree m, OrderedCorrectZero hm T ∧
      ∀ p, Legal (target (by omega : 0<m)) (some 0) p → orderedCost p T≤m+smallHeight (smallProject false t) := by
  let rest:=List.finRange m
  refine ⟨orderedScanPairs left t rest,?_,?_⟩
  · intro p hp
    rw [ordered_scan_eval]
    have hrep : scanRep p left rest = chooseMin p := by
      funext j
      rw [scanRep_value]
      have hj : j∈rest := by simp [rest]
      simp [hj]
    rw [hrep,lift_ordered_eval]
    apply ht (p∘chooseMin p) (hp.1.comp (chooseMin_inj p))
    · obtain ⟨x,hx⟩ := (Finite.surjective_of_injective hp.1) (key0 hm)
      have hs : p x≤target (by omega : 0<m) := by rw [hx]; change (0:Nat) ≤ 1; decide
      exact ⟨pairOf x,by rw [Function.comp_apply,min_of_small hm p hp x hs,hx]⟩
    · obtain ⟨x,hx⟩ := (Finite.surjective_of_injective hp.1) (target (by omega : 0<m))
      exact ⟨pairOf x,by rw [Function.comp_apply,min_of_small hm p hp x (le_of_eq hx),hx]⟩
  · intro p hp
    rw [← dropFirst_cost,drop_ordered_scan]
    exact (actualCost_le_height _ _).trans (by simpa [rest] using scanPairs_height left (smallProject false t) rest)

#print axioms ordered_upper_reduction
end MatchingCount.RankTwo.AnnZero.ExactCandidate
