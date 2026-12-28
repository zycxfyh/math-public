import MatchTable
namespace MatchingCount

def actualCost {m : Nat} (p : Order m) : Tree m → Nat
  | .leaf _ => 0
  | .ask a b y n => (if p a < p b then actualCost p y else actualCost p n) + 1

theorem actualCost_le_height {m : Nat} (p : Order m) (t : Tree m) :
    actualCost p t ≤ height t := by
  induction t with
  | leaf _ => rfl
  | ask a b y n iy inn =>
    by_cases h : p a < p b <;> simp [actualCost,height,h] <;> omega

def truncate {m : Nat} (fallback : Key m) : Nat → Tree m → Tree m
  | _, .leaf x => .leaf x
  | 0, .ask _ _ _ _ => .leaf fallback
  | d+1, .ask a b y n => .ask a b (truncate fallback d y) (truncate fallback d n)

theorem truncate_height {m : Nat} (x : Key m) (d : Nat) (t : Tree m) :
    height (truncate x d t) ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [truncate,height]
  | succ d ih =>
    cases t with
    | leaf y => simp [truncate,height]
    | ask a b y n =>
      have hy := ih y
      have hn := ih n
      simp [truncate,height]
      omega

theorem truncate_correct_path {m : Nat} (x : Key m) (p : Order m) (d : Nat) (t : Tree m)
    (hc : actualCost p t ≤ d) : eval p (truncate x d t) = eval p t := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf y => rfl
    | ask a b y n =>
      by_cases h : p a < p b <;> simp [actualCost,h] at hc
  | succ d ih =>
    cases t with
    | leaf y => rfl
    | ask a b y n =>
      by_cases h : p a < p b
      · have hy : actualCost p y ≤ d := by simpa [actualCost,h] using hc
        simpa [truncate,eval,h] using ih y hy
      · have hn : actualCost p n ≤ d := by simpa [actualCost,h] using hc
        simpa [truncate,eval,h] using ih n hn

-- Even if an algorithm is allowed arbitrary longer behavior on inputs
-- inconsistent with its announced count, its feasible worst-case bound
-- can be converted to a globally bounded tree by truncating such paths.
def PathExact {m : Nat} (k : Key m) (ann : Option Nat) (d : Nat) : Prop :=
  (∃ t : Tree m, Correct k ann [] t ∧ ∀ p, Legal k ann p → actualCost p t ≤ d) ∧
  ∀ t : Tree m, (∀ p, Legal k ann p → actualCost p t < d) → ¬ Correct k ann [] t

theorem exact_path_model {m : Nat} {k : Key m} {ann : Option Nat} {d : Nat}
    (hd : 0<d) (h : Exact k ann d) : PathExact k ann d := by
  obtain ⟨⟨t,ht,hc⟩,hl⟩ := h
  refine ⟨⟨t,hc,fun p _ => (actualCost_le_height p t).trans ht⟩,?_⟩
  intro t hcost hcorrect
  let t' := truncate k (d-1) t
  have ht' : height t' < d := by
    have hh := truncate_height k (d-1) t
    dsimp [t']
    omega
  apply hl t' ht'
  intro p hp hcs
  have hc' : actualCost p t ≤ d-1 := by have := hcost p hp; omega
  have he := truncate_correct_path k p (d-1) t hc'
  simpa [t',he] using hcorrect p hp hcs

-- This verifies the decision-tree convention for every entry in the table.
theorem n6_median_unannounced_actual : PathExact (2 : Key 3) none 8 :=
  exact_path_model (by decide) N6K3Uexact
theorem n6_median_match_r0_actual : PathExact (2 : Key 3) (some 0) 5 :=
  exact_path_model (by decide) N6K3R0exact
theorem n6_median_match_r1_actual : PathExact (2 : Key 3) (some 1) 7 :=
  exact_path_model (by decide) N6K3R1exact

#print axioms actualCost_le_height
#print axioms truncate_correct_path
#print axioms exact_path_model
#print axioms n6_median_unannounced_actual
#print axioms n6_median_match_r0_actual
#print axioms n6_median_match_r1_actual
end MatchingCount

