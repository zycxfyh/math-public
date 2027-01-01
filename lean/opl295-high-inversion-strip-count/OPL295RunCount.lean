/- OPL295 Stage 2: count positive false-run lengths, not marked positions.
   A zero entry corresponds to adjacent marked positions. -/
import OPL295Run
import Init.Data.List.Nat.Sum

namespace OPL295

/-- Initial false run length and subsequent false-run lengths, including
    zero lengths at each following true separator. -/
def splitFalseRuns : List Bool → Nat × List Nat
  | [] => (0,[])
  | false :: xs =>
    ((splitFalseRuns xs).1 + 1,(splitFalseRuns xs).2)
  | true :: xs =>
    (0,(splitFalseRuns xs).1 :: (splitFalseRuns xs).2)

def falseRunLengths (l : List Bool) : List Nat :=
  (splitFalseRuns l).1 :: (splitFalseRuns l).2

def positiveFalseRuns (l : List Bool) : List Nat :=
  (falseRunLengths l).filter (fun k => decide (0 < k))

def falseMass (l : List Bool) : Nat :=
  (l.filter (fun b => !b)).length

theorem initial_false_run (l : List Bool) :
    ∃ s, l = List.replicate (splitFalseRuns l).1 false ++ s := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons b bs ih =>
    cases b
    · obtain ⟨s,hs⟩ := ih
      refine ⟨s,?_⟩
      change false :: bs =
        List.replicate ((splitFalseRuns bs).1+1) false ++ s
      exact congrArg (List.cons false) hs
    · exact ⟨true :: bs,rfl⟩

theorem false_run_member (l : List Bool) (q : Nat)
    (hq : q ∈ falseRunLengths l) :
    ∃ p s, l = p ++ List.replicate q false ++ s := by
  induction l with
  | nil =>
    have h : q = 0 := by simpa [falseRunLengths,splitFalseRuns] using hq
    subst q
    exact ⟨[],[],rfl⟩
  | cons b bs ih =>
    cases b
    · change q ∈ ((splitFalseRuns bs).1+1) :: (splitFalseRuns bs).2 at hq
      rcases List.mem_cons.mp hq with h | h
      · subst q
        obtain ⟨s,hs⟩ := initial_false_run (false :: bs)
        exact ⟨[],s,by simpa [splitFalseRuns] using hs⟩
      · have hm : q ∈ falseRunLengths bs :=
          List.mem_cons_of_mem _ h
        obtain ⟨p,s,hs⟩ := ih hm
        exact ⟨false :: p,s,by rw [hs]; rfl⟩
    · change q ∈ 0 :: falseRunLengths bs at hq
      rcases List.mem_cons.mp hq with h | h
      · subst q
        exact ⟨[],true :: bs,rfl⟩
      · obtain ⟨p,s,hs⟩ := ih h
        exact ⟨true :: p,s,by rw [hs]; rfl⟩

theorem false_run_mass (l : List Bool) :
    (falseRunLengths l).sum = falseMass l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b <;>
      simp [falseRunLengths,splitFalseRuns,falseMass] at ih ⊢ <;> omega

theorem sum_positive_filter (l : List Nat) :
    (l.filter (fun n => decide (0 < n))).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

theorem positive_run_mass (l : List Bool) :
    (positiveFalseRuns l).sum = falseMass l := by
  rw [positiveFalseRuns,sum_positive_filter,false_run_mass]

theorem sum_le_length_mul (l : List Nat) (B : Nat)
    (h : ∀ k ∈ l, k ≤ B) :
    l.sum ≤ l.length*B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The exact mass argument for the sharper bound, conditional only
    on a budget for the number of actual nonempty unmarked runs. -/
theorem false_run_count_pigeonhole (l : List Bool) (R B : Nat)
    (hr : (positiveFalseRuns l).length ≤ R)
    (hm : R*B < falseMass l) :
    ∃ q : Nat, B < q ∧
      ∃ p s : List Bool, l = p ++ List.replicate q false ++ s := by
  apply Classical.byContradiction
  intro hn
  have hbound : ∀ q ∈ positiveFalseRuns l, q ≤ B := by
    intro q hq
    by_cases hle : q ≤ B
    · exact hle
    · have hq' : q ∈ falseRunLengths l :=
        (List.mem_filter.mp hq).1
      obtain ⟨p,s,hs⟩ := false_run_member l q hq'
      exact (hn ⟨q,by omega,p,s,hs⟩).elim
  have hsum := sum_le_length_mul (positiveFalseRuns l) B hbound
  have hmul := Nat.mul_le_mul_right B hr
  rw [positive_run_mass] at hsum
  omega

end OPL295
