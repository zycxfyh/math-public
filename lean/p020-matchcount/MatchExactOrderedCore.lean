import AuditMatchExactZero
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate
inductive SmallOrdered (m : Nat) where
  | leaf (a b : Fin m)
  | ask (a b : Fin m) (yes no : SmallOrdered m)

def smallProject {m : Nat} (first : Bool) : SmallOrdered m → SmallTree m
  | .leaf a b => .leaf (if first then a else b)
  | .ask a b y n => .ask a b (smallProject first y) (smallProject first n)

def orderedSmallEval {m : Nat} (p : Fin m → Key m) : SmallOrdered m → Fin m × Fin m
  | .leaf a b => (a,b)
  | .ask a b y n => if p a<p b then orderedSmallEval p y else orderedSmallEval p n

theorem project_eval {m : Nat} (p : Fin m → Key m) (t : SmallOrdered m) (first : Bool) :
    smallEval p (smallProject first t) = if first then (orderedSmallEval p t).1 else (orderedSmallEval p t).2 := by
  induction t with
  | leaf a b => cases first <;> rfl
  | ask a b y n iy inn =>
    by_cases h:p a<p b <;> simp [smallProject,smallEval,orderedSmallEval,h,iy,inn]

def SmallOrderedCorrect {m : Nat} (hm : 2≤m) (t : SmallOrdered m) : Prop :=
  ∀ p : Fin m → Key m, Function.Injective p → (∃ a, p a=key0 hm) →
    (∃ b, p b=target (by omega : 0<m)) →
    (p (orderedSmallEval p t).1).val=0 ∧ p (orderedSmallEval p t).2=target (by omega : 0<m)
end MatchingCount.RankTwo.AnnZero.ExactCandidate
