/- NCI height-three finite occupancy exchange. Core only.
   R is a nodup finite universe, counts are native List.countP;
   bottom is represented by Option.none, distinct from Option.some atoms. -/
import Init
set_option autoImplicit false

namespace NCIHeight3.Exchange

variable {α : Type}

/-- Partition a selected population by an arbitrary Bool predicate. -/
theorem countPartition (R : List α) (p q : α → Bool) :
    R.countP p =
      R.countP (fun x => p x && q x) + R.countP (fun x => p x && !q x) := by
  simpa only [List.countP_filter] using List.countP_eq_countP_filter_add R p q

/-- A conflict and capacity for all occupied atoms outside imply a free
    outside atom. No duplicate-freeness is needed for this arithmetic fact. -/
theorem existsExchange (R : List α) (o c : α → Bool)
    (hcap : R.countP o ≤ R.countP (fun x => !c x))
    (hconf : 0 < R.countP (fun x => o x && c x)) :
    ∃ a ∈ R, ∃ b ∈ R, o a = true ∧ c a = true ∧
      o b = false ∧ c b = false := by
  have hp := countPartition R o c
  have hq := countPartition R (fun x => !c x) o
  have hcomm : R.countP (fun x => !c x && o x) =
      R.countP (fun x => o x && !c x) := by
    apply List.countP_congr
    intro x _
    simp [Bool.and_comm]
  have hfree : 0 < R.countP (fun x => !c x && !o x) := by omega
  obtain ⟨a, haR, ha⟩ := List.countP_pos_iff.mp hconf
  obtain ⟨b, hbR, hb⟩ := List.countP_pos_iff.mp hfree
  have ha' := Bool.and_eq_true_iff.mp ha
  have hb' := Bool.and_eq_true_iff.mp hb
  have hbc : c b = false := by
    have h := hb'.1
    cases hc : c b <;> simp [hc] at h ⊢
  have hbo : o b = false := by
    have h := hb'.2
    cases ho : o b <;> simp [ho] at h ⊢
  exact ⟨a, haR, b, hbR, ha'.1, ha'.2, hbo, hbc⟩

section Updates

variable [DecidableEq α]

def setAt (p : α → Bool) (a : α) (v : Bool) : α → Bool :=
  fun x => if x = a then v else p x

@[simp] theorem setAtSelf (p : α → Bool) (a : α) (v : Bool) :
    setAt p a v a = v := by simp [setAt]

theorem setAtOther (p : α → Bool) (a x : α) (v : Bool) (h : x ≠ a) :
    setAt p a v x = p x := by simp [setAt, h]

/-- Updating one member of a duplicate-free universe changes exactly one count. -/
theorem setAtCount (R : List α) (nd : R.Nodup) (a : α) (ha : a ∈ R)
    (p : α → Bool) (v : Bool) :
    R.countP (setAt p a v) + (if p a then 1 else 0) =
      R.countP p + (if v then 1 else 0) := by
  obtain ⟨pref, suff, heq, _⟩ := List.eq_append_cons_of_mem ha
  let rest := pref ++ suff
  have hp : R.Perm (a :: rest) := by
    rw [heq]
    exact List.perm_middle
  have hnone : a ∉ rest := (List.nodup_cons.mp (hp.nodup nd)).1
  have hrest : rest.countP (setAt p a v) = rest.countP p := by
    apply List.countP_congr
    intro x hx
    have hne : x ≠ a := by
      intro h
      subst x
      exact hnone hx
    simp [setAt, hne]
  rw [hp.countP_eq (setAt p a v), hp.countP_eq p]
  simp only [List.countP_cons, setAtSelf, hrest]
  omega

theorem setAtAnd (o c : α → Bool) (a : α) (v : Bool) :
    (fun x => setAt o a v x && c x) = setAt (fun x => o x && c x) a (v && c a) := by
  funext x
  by_cases h : x = a <;> simp [setAt, h]

/-- Exact leaf representation in the native Option sum type. -/
def leaf (a : α) : Option α → Bool
  | none => true
  | some x => decide (x = a)

def state (bottom : Bool) (o : α → Bool) : Option α → Bool
  | none => bottom
  | some x => o x

def AddLegal (o : α → Bool) (a : α) : Prop :=
  ∀ x, leaf a x = true → state false o x = false

def SubLegal (o : α → Bool) (a : α) : Prop :=
  ∀ x, leaf a x = true → state true o x = true

/-- Addition from absent bottom: disjointness and exact union, not just counts. -/
theorem legalAdd (o : α → Bool) (a : α) (ha : o a = false) :
    AddLegal o a ∧
      ∀ x, state true (setAt o a true) x = (state false o x || leaf a x) := by
  refine ⟨?_, ?_⟩
  · intro x h
    cases x with
    | none => rfl
    | some x =>
      have hx : x = a := by simpa [leaf] using h
      subst x
      exact ha
  · intro x
    cases x with
    | none => rfl
    | some x =>
      by_cases h : x = a <;> simp [state, leaf, setAt, h]

/-- Subtraction from present bottom: containment and exact set difference. -/
theorem legalSub (o : α → Bool) (a : α) (ha : o a = true) :
    SubLegal o a ∧
      ∀ x, state false (setAt o a false) x = (state true o x && !leaf a x) := by
  refine ⟨?_, ?_⟩
  · intro x h
    cases x with
    | none => rfl
    | some x =>
      have hx : x = a := by simpa [leaf] using h
      subst x
      exact ha
  · intro x
    cases x with
    | none => rfl
    | some x =>
      by_cases h : x = a <;> simp [state, leaf, setAt, h]

/-- The specified two legal moves, on predicates of occupied shared atoms. -/
def swapped (o : α → Bool) (a b : α) : α → Bool :=
  setAt (setAt o b true) a false

theorem legalSwap (o c : α → Bool) (a b : α)
    (hao : o a = true) (_hac : c a = true)
    (hbo : o b = false) (hbc : c b = false) :
    AddLegal o b ∧ SubLegal (setAt o b true) a ∧
      (∀ x, state true (setAt o b true) x = (state false o x || leaf b x)) ∧
      (∀ x, state false (swapped o a b) x =
         (state true (setAt o b true) x && !leaf a x)) := by
  have hne : a ≠ b := by
    intro h
    subst b
    simp_all
  have hsa : setAt o b true a = true := by simp [setAt, hne, hao]
  have ha := legalAdd o b hbo
  have hb := legalSub (setAt o b true) a hsa
  exact ⟨ha.1, hb.1, ha.2, hb.2⟩

/-- The two moves preserve the occupancy count and decrease conflicts exactly one. -/
theorem swapCounts (R : List α) (nd : R.Nodup) (o c : α → Bool) (a b : α)
    (haR : a ∈ R) (hbR : b ∈ R) (hao : o a = true) (hac : c a = true)
    (hbo : o b = false) (hbc : c b = false) :
    R.countP (swapped o a b) = R.countP o ∧
      R.countP (fun x => swapped o a b x && c x) + 1 =
        R.countP (fun x => o x && c x) := by
  have hne : a ≠ b := by
    intro h
    subst b
    simp_all
  let op := setAt o b true
  have hopA : op a = true := by simp [op, setAt, hne, hao]
  have hd1 := setAtCount R nd b hbR o true
  simp [hbo] at hd1
  have hd2 := setAtCount R nd a haR op false
  simp [hopA] at hd2
  have hp1 : R.countP (fun x => op x && c x) = R.countP (fun x => o x && c x) := by
    have hs := setAtCount R nd b hbR (fun x => o x && c x) false
    simp [hbo, hbc] at hs
    change R.countP (fun x => setAt o b true x && c x) = _
    rw [setAtAnd]
    simpa [hbc] using hs
  have hp2 : R.countP (fun x => swapped o a b x && c x) + 1 =
      R.countP (fun x => op x && c x) := by
    have hs := setAtCount R nd a haR (fun x => op x && c x) false
    simp [hopA, hac] at hs
    change R.countP (fun x => setAt op a false x && c x) + 1 = _
    rw [setAtAnd]
    simpa using hs
  refine ⟨?_, by omega⟩
  change R.countP (setAt op a false) = _
  change R.countP op = R.countP o + 1 at hd1
  omega

/-- Finite witness trace of exactly k exchanges; each step stores the
    native mathematical legality guards, plus membership and neighbour flags. -/
inductive ClearTrace (R : List α) (c : α → Bool) :
    Nat → (α → Bool) → (α → Bool) → Prop
  | done (o : α → Bool) : ClearTrace R c 0 o o
  | step {k : Nat} {o final : α → Bool} (a b : α)
      (haR : a ∈ R) (hbR : b ∈ R)
      (hao : o a = true) (hac : c a = true)
      (hbo : o b = false) (hbc : c b = false)
      (hadd : AddLegal o b) (hsub : SubLegal (setAt o b true) a)
      (rest : ClearTrace R c k (swapped o a b) final) :
      ClearTrace R c (k+1) o final

/-- Strong induction on the exact number of occupied neighbours. -/
theorem clearByCount (R : List α) (nd : R.Nodup) (c : α → Bool) (n : Nat) :
    ∀ (o : α → Bool), R.countP (fun x => o x && c x) = n →
      R.countP o ≤ R.countP (fun x => !c x) →
      ∃ final : α → Bool, ClearTrace R c n o final ∧
        R.countP final = R.countP o ∧ R.countP (fun x => final x && c x) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro o hn hcap
    by_cases hz : n = 0
    · have hzero : R.countP (fun x => o x && c x) = 0 := by omega
      refine ⟨o, ?_, rfl, hzero⟩
      rw [hz]
      exact ClearTrace.done o
    · have hpos : 0 < R.countP (fun x => o x && c x) := by omega
      obtain ⟨a, haR, b, hbR, hao, hac, hbo, hbc⟩ := existsExchange R o c hcap hpos
      let op := swapped o a b
      have hc := swapCounts R nd o c a b haR hbR hao hac hbo hbc
      have hl := legalSwap o c a b hao hac hbo hbc
      have hdec : R.countP (fun x => op x && c x) + 1 = n := by
        change R.countP (fun x => swapped o a b x && c x) + 1 = n
        omega
      have hlt : R.countP (fun x => op x && c x) < n := by omega
      have hcap' : R.countP op ≤ R.countP (fun x => !c x) := by
        change R.countP (swapped o a b) ≤ _
        omega
      obtain ⟨final, trace, hcount, hzero⟩ :=
        ih _ hlt op rfl hcap'
      have tr := ClearTrace.step a b haR hbR hao hac hbo hbc hl.1 hl.2.1 trace
      have tr' : ClearTrace R c n o final := by
        rw [← hdec]
        exact tr
      refine ⟨final, tr', ?_, hzero⟩
      exact hcount.trans hc.1

/-- Complete clearing with exact cardinality preservation and every occupied
    atom outside the neighbour set; the trace length is the initial conflict count. -/
theorem clearNeighbours (R : List α) (nd : R.Nodup) (o c : α → Bool)
    (hcap : R.countP o ≤ R.countP (fun x => !c x)) :
    ∃ final : α → Bool,
      ClearTrace R c (R.countP (fun x => o x && c x)) o final ∧
      R.countP final = R.countP o ∧
      ∀ x ∈ R, ¬ (final x && c x) := by
  obtain ⟨final, trace, hc, hz⟩ := clearByCount R nd c _ o rfl hcap
  exact ⟨final, trace, hc, List.countP_eq_zero.mp hz⟩

end Updates

#print axioms countPartition
#print axioms existsExchange
#print axioms setAtSelf
#print axioms setAtOther
#print axioms setAtCount
#print axioms setAtAnd
#print axioms legalAdd
#print axioms legalSub
#print axioms legalSwap
#print axioms swapCounts
#print axioms clearByCount
#print axioms clearNeighbours

end NCIHeight3.Exchange
