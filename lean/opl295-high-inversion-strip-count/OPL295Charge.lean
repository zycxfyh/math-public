/- OPL295 Stage3: sharp run-count charging.
   The last marked value immediately before an unmarked value must be
   a right endpoint of an increasing pair. Distinct such values charge
   distinct right-endpoint occurrences, so no run-search oracle is needed. -/
import OPL295Endpoints

open scoped List
namespace OPL295

theorem marked_before_unmarked_right (p : List Nat) (x y : Nat) (s : List Nat)
    (hn : (p ++ x :: y :: s).Nodup)
    (hx : mark (p ++ x :: y :: s) x = true)
    (hy : mark (p ++ x :: y :: s) y = false) :
    x ∈ rightEndpoints (p ++ x :: y :: s) := by
  let l := p ++ x :: y :: s
  have hnp : x ∉ p := by
    intro h
    exact (List.nodup_append.mp hn).2.2 x h x (by simp) rfl
  have hnt : x ∉ y :: s := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have hmark : x ∈ leftEndpoints l ∨ x ∈ rightEndpoints l := by
    simpa [l,mark,allEndpoints] using hx
  have hXY : [x,y] <+ l := by
    have h : [x,y] <+ x :: y :: s :=
      ((List.nil_sublist s).cons_cons y).cons_cons x
    exact h.trans (List.sublist_append_right p _)
  have hxy : ¬ x < y := by
    intro h
    have hh := (inc_pair_marked l x y h hXY).2
    exact Bool.false_ne_true (hy.symm.trans hh)
  rcases hmark with hleft | hright
  · have hleft' : x ∈ leftEndpoints (x :: y :: s) :=
      (left_endpoint_append_of_not_mem p (x :: y :: s) x hnp).mp hleft
    rw [leftEndpoints,List.mem_append] at hleft'
    rcases hleft' with hrepl | htail
    · have hpos : 0 < ((y :: s).filter (fun z => decide (x < z))).length := by
        have hh := (List.mem_replicate.mp hrepl).1
        omega
      obtain ⟨b,hb⟩ := List.exists_mem_of_length_pos hpos
      have hxb : x < b := by simpa using (List.mem_filter.mp hb).2
      rcases List.mem_cons.mp (List.mem_filter.mp hb).1 with hb' | hb'
      · subst b
        exact (hxy hxb).elim
      · have hYB : [y,b] <+ l := by
          have h : [y,b] <+ y :: s :=
            (List.singleton_sublist.mpr hb').cons_cons y
          exact (h.cons x).trans (List.sublist_append_right p _)
        have hyb : ¬ y < b := by
          intro h
          have hh := (inc_pair_marked l y b h hYB).1
          exact Bool.false_ne_true (hy.symm.trans hh)
        omega
    · exact (hnt (left_endpoints_subset (y :: s) htail)).elim
  · exact hright

/-- Values at transitions from marked to unmarked, counted once. -/
def boundaryValues (P : Nat → Bool) : List Nat → List Nat
  | [] => []
  | [_] => []
  | x :: y :: xs =>
    if P x = true ∧ P y = false then x :: boundaryValues P (y :: xs)
    else boundaryValues P (y :: xs)

theorem boundary_values_sublist (P : Nat → Bool) (l : List Nat) :
    boundaryValues P l <+ l := by
  induction l with
  | nil => exact List.nil_sublist _
  | cons x xs ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons y ys =>
      by_cases h : P x = true ∧ P y = false
      · simpa [boundaryValues,h] using ih.cons_cons x
      · simpa [boundaryValues,h] using ih.cons x

theorem boundary_value_split (P : Nat → Bool) (l : List Nat) (a : Nat)
    (ha : a ∈ boundaryValues P l) :
    ∃ p y s, l = p ++ a :: y :: s ∧ P a = true ∧ P y = false := by
  induction l with
  | nil => simp [boundaryValues] at ha
  | cons x xs ih =>
    cases xs with
    | nil => simp [boundaryValues] at ha
    | cons y ys =>
      by_cases h : P x = true ∧ P y = false
      · rw [boundaryValues,if_pos h] at ha
        rcases List.mem_cons.mp ha with hEq | ht
        · subst a
          exact ⟨[],y,ys,rfl,h.1,h.2⟩
        · obtain ⟨p,b,s,he,h1,h2⟩ := ih ht
          exact ⟨x :: p,b,s,by rw [he]; rfl,h1,h2⟩
      · rw [boundaryValues,if_neg h] at ha
        obtain ⟨p,b,s,he,h1,h2⟩ := ih ha
        exact ⟨x :: p,b,s,by rw [he]; rfl,h1,h2⟩

/-- Exact number of nonempty unmarked runs is the number of marked
    → unmarked transitions plus the possibly unmarked first entry. -/
theorem positive_runs_boundary_count (P : Nat → Bool) (l : List Nat) :
    (positiveFalseRuns (l.map P)).length =
      (boundaryValues P l).length +
        (if (l.map P).head? = some false then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases hx : P x <;>
        simp [positiveFalseRuns,falseRunLengths,splitFalseRuns,boundaryValues,hx]
    | cons y ys =>
      cases hx : P x <;> cases hy : P y <;>
        simp [positiveFalseRuns,falseRunLengths,splitFalseRuns,boundaryValues,hx,hy] at ih ⊢ <;>
        omega

theorem marked_run_count_le (l : List Nat) (hn : l.Nodup) :
    (positiveFalseRuns (markWord l)).length ≤ noninv l + 1 := by
  have hN := (boundary_values_sublist (mark l) l).nodup hn
  have hsub : boundaryValues (mark l) l ⊆ rightEndpoints l := by
    intro a ha
    obtain ⟨p,y,s,he,hx,hy⟩ := boundary_value_split (mark l) l a ha
    rw [he] at hn hx hy ⊢
    exact marked_before_unmarked_right p a y s hn hx hy
  have hc := hN.length_le_of_subset hsub
  rw [right_endpoint_length] at hc
  unfold markWord
  rw [positive_runs_boundary_count]
  split <;> omega

/-- The exact paper threshold now gives an actual contiguous unmarked
    run of length at least m−1, using the stronger run charging. -/
theorem long_unmarked_run (l : List Nat) (hn : l.Nodup) (m : Nat)
    (hm : 2 ≤ m) (hbudget : m * (noninv l + 1) ≤ l.length + 1) :
    ∃ p b s : List Nat, l = p ++ b ++ s ∧ m-1 ≤ b.length ∧
      (∀ x ∈ b, mark l x = false) := by
  have hr := marked_run_count_le l hn
  have hmass := marked_word_mass l hn
  have hm' : m = (m-2)+2 := by omega
  have hmul : m * (noninv l+1) =
      (noninv l+1)*(m-2)+2*noninv l+2 := by
    calc
      m*(noninv l+1) = ((m-2)+2)*(noninv l+1) := by rw [← hm']
      _ = (noninv l+1)*(m-2)+2*noninv l+2 := by
        rw [Nat.add_mul,Nat.mul_comm (m-2),Nat.mul_add]
        omega
  have hlong : (noninv l+1)*(m-2) < falseMass (markWord l) := by omega
  obtain ⟨q,hq,pb,sb,hword⟩ :=
    false_run_count_pigeonhole (markWord l) (noninv l+1) (m-2) hr hlong
  rw [List.append_assoc] at hword
  change l.map (mark l) = _ at hword
  obtain ⟨p,rest,hEq,_,hrest⟩ := List.map_eq_append_iff.mp hword
  obtain ⟨b,s,hEq',hb,_⟩ := List.map_eq_append_iff.mp hrest
  have hlen : b.length = q := by
    have hh := congrArg List.length hb
    simpa using hh
  refine ⟨p,b,s,?_,by omega,?_⟩
  · rw [hEq,hEq',List.append_assoc]
  · intro x hx
    have hh : mark l x ∈ b.map (mark l) := List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [hb] at hh
    exact (List.mem_replicate.mp hh).2

end OPL295
