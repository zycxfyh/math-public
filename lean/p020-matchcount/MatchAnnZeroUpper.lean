import MatchAnnZeroLower
namespace MatchingCount.RankTwo.AnnZero

-- A selection tree on m labels (not 2m); its rank correctness is stated
-- on arbitrary injective positions with ranks 0 and 1 represented.
inductive SmallTree (m : Nat) where
  | leaf (j : Fin m)
  | ask (a b : Fin m) (yes no : SmallTree m)

def smallHeight {m : Nat} : SmallTree m → Nat
  | .leaf _ => 0
  | .ask _ _ y n => max (smallHeight y) (smallHeight n)+1

def smallEval {m : Nat} (p : Fin m → Key m) : SmallTree m → Fin m
  | .leaf j => j
  | .ask a b y n => if p a < p b then smallEval p y else smallEval p n

def SmallCorrect {m : Nat} (hm : 2≤m) (t : SmallTree m) : Prop :=
  ∀ p : Fin m → Key m, Function.Injective p → (∃ a, p a=key0 hm) →
    (∃ b, p b=target (by omega : 0<m)) → p (smallEval p t)=target (by omega : 0<m)

def liftSmall {m : Nat} (rep : Fin m→Key m) : SmallTree m → Tree m
  | .leaf j => .leaf (rep j)
  | .ask a b y n => .ask (rep a) (rep b) (liftSmall rep y) (liftSmall rep n)

theorem lift_height {m : Nat} (rep : Fin m→Key m) (t : SmallTree m) : height (liftSmall rep t)=smallHeight t := by
  induction t <;> simp_all [liftSmall,height,smallHeight]

theorem lift_eval {m : Nat} (p : Order m) (rep : Fin m→Key m) (t : SmallTree m) :
    eval p (liftSmall rep t)=rep (smallEval (p∘rep) t) := by
  induction t with
  | leaf _ => rfl
  | ask a b y n iy inn => by_cases h:p (rep a)<p (rep b) <;> simp [liftSmall,eval,smallEval,Function.comp_def,h,iy,inn]

def chooseMin {m : Nat} (p : Order m) (j : Fin m) : Key m :=
  if p (left j)<p (right j) then left j else right j

def scanRep {m : Nat} (p : Order m) (rep : Fin m→Key m) : List (Fin m) → (Fin m→Key m)
  | [] => rep
  | j::rest => scanRep p (Function.update rep j (chooseMin p j)) rest

def scanPairs {m : Nat} (rep : Fin m→Key m) (t : SmallTree m) : List (Fin m) → Tree m
  | [] => liftSmall rep t
  | j::rest => .ask (left j) (right j) (scanPairs (Function.update rep j (left j)) t rest) (scanPairs (Function.update rep j (right j)) t rest)

theorem scanPairs_height {m : Nat} (rep : Fin m→Key m) (t : SmallTree m) (rest : List (Fin m)) :
    height (scanPairs rep t rest) ≤ rest.length+smallHeight t := by
  induction rest generalizing rep with
  | nil => simp [scanPairs,lift_height]
  | cons j tail ih =>
    have h1:=ih (Function.update rep j (left j))
    have h2:=ih (Function.update rep j (right j))
    simp only [scanPairs,height,List.length_cons]
    omega

theorem scanPairs_eval {m : Nat} (p : Order m) (rep : Fin m→Key m) (t : SmallTree m) (rest : List (Fin m)) :
    eval p (scanPairs rep t rest) = eval p (liftSmall (scanRep p rep rest) t) := by
  induction rest generalizing rep with
  | nil => rfl
  | cons j tail ih =>
    by_cases h:p (left j)<p (right j) <;> simp [scanPairs,scanRep,chooseMin,eval,h,ih]

theorem scanRep_value {m : Nat} (p : Order m) (rep : Fin m→Key m) (rest : List (Fin m)) (j : Fin m) :
    scanRep p rep rest j = if j∈rest then chooseMin p j else rep j := by
  induction rest generalizing rep with
  | nil => simp [scanRep]
  | cons i tail ih =>
    simp only [scanRep,ih,List.mem_cons]
    by_cases h:j∈tail
    · simp [h]
    · by_cases hi:j=i
      · subst j; simp [h]
      · simp [h,hi]

theorem chooseMin_pair {m : Nat} (p : Order m) (j : Fin m) : pairOf (chooseMin p j)=j := by
  unfold chooseMin; split <;> simp [pairOf_left,pairOf_right]

theorem chooseMin_inj {m : Nat} (p : Order m) : Function.Injective (chooseMin p) := by
  intro a b h
  simpa only [chooseMin_pair] using congrArg pairOf h

theorem no_full_pair {m : Nat} (hm : 2≤m) (p : Order m) (hp : Legal (target (by omega : 0<m)) (some 0) p) (j : Fin m) :
    ¬(p (left j) ≤ target (by omega : 0<m) ∧ p (right j) ≤ target (by omega : 0<m)) := by
  intro h
  have hh : j ∈ Finset.univ.filter (fun i : Fin m => p (left i) ≤ target (by omega : 0<m) ∧ p (right i) ≤ target (by omega : 0<m)) := by simp [h]
  have hc := Finset.card_pos.mpr ⟨j,hh⟩
  have hz : pairCount p (target (by omega : 0<m))=0 := hp.2
  unfold pairCount at hz
  omega

theorem min_of_small {m : Nat} (hm : 2≤m) (p : Order m) (hp : Legal (target (by omega : 0<m)) (some 0) p)
    (x : Key m) (hx : p x ≤ target (by omega : 0<m)) : chooseMin p (pairOf x)=x := by
  generalize h : pairOf x=j at *
  have hh := pair_same x
  rw [h] at hh
  rcases hh with he|he
  · rw [he] at hx ⊢
    unfold chooseMin
    by_cases hc:p (left j)<p (right j)
    · simp [hc]
    · exact False.elim (no_full_pair hm p hp j ⟨hx,(le_of_not_gt hc).trans hx⟩)
  · rw [he] at hx ⊢
    unfold chooseMin
    by_cases hc:p (left j)<p (right j)
    · exact False.elim (no_full_pair hm p hp j ⟨(le_of_lt hc).trans hx,hx⟩)
    · simp [hc]

theorem upper_reduction {m : Nat} (hm : 2≤m) (t : SmallTree m) (ht : SmallCorrect hm t) :
    ∃ T : Tree m, height T ≤ m+smallHeight t ∧ Correct (target (by omega : 0<m)) (some 0) [] T := by
  let rest := List.finRange m
  refine ⟨scanPairs left t rest,?_,?_⟩
  · have h := scanPairs_height left t rest
    simpa [rest] using h
  · intro p hp _
    rw [scanPairs_eval]
    have hrep : scanRep p left rest = chooseMin p := by
      funext j
      rw [scanRep_value]
      have hj : j∈rest := by simp [rest]
      simp [hj]
    rw [hrep,lift_eval]
    apply ht (p∘chooseMin p) (hp.1.comp (chooseMin_inj p))
    · obtain ⟨x,hx⟩ := (Finite.surjective_of_injective hp.1) (key0 hm)
      have hs : p x≤target (by omega : 0<m) := by rw [hx]; change (0:Nat) ≤ 1; decide
      exact ⟨pairOf x,by rw [Function.comp_apply,min_of_small hm p hp x hs,hx]⟩
    · obtain ⟨x,hx⟩ := (Finite.surjective_of_injective hp.1) (target (by omega : 0<m))
      exact ⟨pairOf x,by rw [Function.comp_apply,min_of_small hm p hp x (le_of_eq hx),hx]⟩
end MatchingCount.RankTwo.AnnZero
