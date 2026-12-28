import AuditMatchRankTwo
namespace MatchingCount
namespace RankTwo

def mate {m : Nat} (x : Key m) : Key m :=
  if x = left (pairOf x) then right (pairOf x) else left (pairOf x)

theorem mate_left {m : Nat} (j : Fin m) : mate (left j) = right j := by simp [mate,pairOf_left]
theorem mate_right {m : Nat} (j : Fin m) : mate (right j) = left j := by simp [mate,pairOf_right,Ne.symm (pair_distinct j)]

theorem mate_rank_zero {m : Nat} (hm : 0 < m) (p : Order m) (hp : Legal (target hm) (some 1) p)
    (x : Key m) (hx : p x = target hm) : (p (mate x)).val = 0 := by
  obtain ⟨j,hl,hr⟩ := exists_top_pair hm p hp
  have hsmall : p x ≤ target hm := le_of_eq hx
  have hn := two_positions_distinct p hp.1 j
  rcases small_key_in_pair hm p hp.1 j hl hr x hsmall with he|he
  · rw [he,mate_left]
    rw [he] at hx
    have h := congrArg Fin.val hx
    change (p (left j)).val = 1 at h
    change (p (right j)).val ≤ 1 at hr
    omega
  · rw [he,mate_right]
    rw [he] at hx
    have h := congrArg Fin.val hx
    change (p (right j)).val = 1 at h
    change (p (left j)).val ≤ 1 at hl
    omega

-- Explicit ordered-output comparison trees. Fixing a matching makes mate a free label lookup.
inductive OrderedTree (m : Nat) where
  | leaf (first second : Key m)
  | ask (a b : Key m) (yes no : OrderedTree m)

def orderedEval {m : Nat} (p : Order m) : OrderedTree m → Key m × Key m
  | .leaf a b => (a,b)
  | .ask a b y n => if p a < p b then orderedEval p y else orderedEval p n

def orderedCost {m : Nat} (p : Order m) : OrderedTree m → Nat
  | .leaf _ _ => 0
  | .ask a b y n => (if p a < p b then orderedCost p y else orderedCost p n)+1

def addMate {m : Nat} : Tree m → OrderedTree m
  | .leaf x => .leaf (mate x) x
  | .ask a b y n => .ask a b (addMate y) (addMate n)

def dropFirst {m : Nat} : OrderedTree m → Tree m
  | .leaf _ x => .leaf x
  | .ask a b y n => .ask a b (dropFirst y) (dropFirst n)

theorem addMate_eval {m : Nat} (p : Order m) (t : Tree m) :
    orderedEval p (addMate t) = (mate (eval p t),eval p t) := by
  induction t with
  | leaf _ => rfl
  | ask a b y n iy inn => by_cases h : p a < p b <;> simp [addMate,orderedEval,eval,h,iy,inn]

theorem addMate_cost {m : Nat} (p : Order m) (t : Tree m) : orderedCost p (addMate t) = actualCost p t := by
  induction t with
  | leaf _ => rfl
  | ask a b y n iy inn => by_cases h : p a < p b <;> simp [addMate,orderedCost,actualCost,h,iy,inn]

theorem dropFirst_eval {m : Nat} (p : Order m) (t : OrderedTree m) : eval p (dropFirst t) = (orderedEval p t).2 := by
  induction t with
  | leaf _ _ => rfl
  | ask a b y n iy inn => by_cases h : p a < p b <;> simp [dropFirst,orderedEval,eval,h,iy,inn]

theorem dropFirst_cost {m : Nat} (p : Order m) (t : OrderedTree m) : actualCost p (dropFirst t) = orderedCost p t := by
  induction t with
  | leaf _ _ => rfl
  | ask a b y n iy inn => by_cases h : p a < p b <;> simp [dropFirst,orderedCost,actualCost,h,iy,inn]

def OrderedCorrect {m : Nat} (hm : 0 < m) (t : OrderedTree m) : Prop :=
  ∀ p, Legal (target hm) (some 1) p → (p (orderedEval p t).1).val = 0 ∧ p (orderedEval p t).2 = target hm

theorem ordered_top2_exact {m : Nat} (hm : 0 < m) :
    (∃ t : OrderedTree m, OrderedCorrect hm t ∧ ∀ p, Legal (target hm) (some 1) p → orderedCost p t ≤ m) ∧
    ∀ t : OrderedTree m, (∀ p, Legal (target hm) (some 1) p → orderedCost p t < m) → ¬ OrderedCorrect hm t := by
  obtain ⟨⟨t,hc,hcost⟩,hl⟩ := arbitrary_rank2_ann1_actual hm
  refine ⟨⟨addMate t,?_,?_⟩,?_⟩
  · intro p hp
    rw [addMate_eval]
    have h := hc p hp (by simp [Respects])
    exact ⟨mate_rank_zero hm p hp _ h,h⟩
  · intro p hp
    rw [addMate_cost]
    exact hcost p hp
  · intro tr hcost hc'
    apply hl (dropFirst tr) (fun p hp => by simpa only [dropFirst_cost] using hcost p hp)
    intro p hp _
    rw [dropFirst_eval]
    exact (hc' p hp).2
#print axioms ordered_top2_exact
#check ordered_top2_exact
end RankTwo
end MatchingCount
