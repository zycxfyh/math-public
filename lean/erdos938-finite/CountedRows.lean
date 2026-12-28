import NthBridge

/-! A cardinality sandwich eliminates all per-point forward rank lookups.
    Every row's interval endpoints and exact native count must be checked.
    Frozen external counts are only expected values, not accepted evidence. -/
namespace Erdos938Finite

def rowLength : Axis → ℕ → Bounds → ℕ
  | .b,b,q => if Squarefree b then q.hi+1-q.lo else 0
  | .a,a,q => ((List.range' q.lo (q.hi+1-q.lo)).filter (fun b => decide (Squarefree b))).length

theorem rowValues_length (ax : Axis) (i : ℕ) (q : Bounds) :
    (rowValues ax i q).length = rowLength ax i q := by
  cases ax with
  | b => by_cases h : Squarefree i <;> simp [rowValues,rowLength,bValues,h]
  | a => simp [rowValues,rowLength,aValues]

def boundAt (rs : List Bounds) (start i : ℕ) : Bounds :=
  (rs[i-start]?).getD ⟨0,0⟩

def rowsOK (ax : Axis) (start : ℕ) : List Bounds → Bool
  | [] => true
  | q::qs => bracketOK (rowMap ax start) 10000000000000000001
       10001000000000000000 (rowFirst ax) q.lo q.hi && rowsOK ax (start+1) qs

def countRows (ax : Axis) (start : ℕ) : List Bounds → ℕ
  | [] => 0
  | q::qs => rowLength ax start q + countRows ax (start+1) qs

theorem rowsOK_append (ax : Axis) (start : ℕ) (rs ss : List Bounds) :
    rowsOK ax start (rs++ss) =
    (rowsOK ax start rs && rowsOK ax (start+rs.length) ss) := by
  induction rs generalizing start with
  | nil => simp [rowsOK]
  | cons q qs ih =>
    simp only [List.cons_append,rowsOK,List.length_cons,ih,Bool.and_assoc]
    rw [show start+1+qs.length=start+(qs.length+1) by omega]

theorem countRows_append (ax : Axis) (start : ℕ) (rs ss : List Bounds) :
    countRows ax start (rs++ss) =
    countRows ax start rs + countRows ax (start+rs.length) ss := by
  induction rs generalizing start with
  | nil => simp [countRows]
  | cons q qs ih =>
    simp only [List.cons_append,countRows,List.length_cons,ih,Nat.add_assoc]
    rw [Nat.add_comm 1 qs.length]

theorem rowsOK_at {ax : Axis} {start i : ℕ} {rs : List Bounds}
    (ok : rowsOK ax start rs=true) (hlo : start ≤ i) (hhi : i<start+rs.length) :
    bracketOK (rowMap ax i) 10000000000000000001 10001000000000000000
      (rowFirst ax) (boundAt rs start i).lo (boundAt rs start i).hi=true := by
  induction rs generalizing start with
  | nil => simp at hhi; omega
  | cons q qs ih =>
    simp only [rowsOK,Bool.and_eq_true] at ok
    by_cases h : i=start
    · subst i
      simpa [boundAt] using ok.1
    · have hi : start+1 ≤ i := by omega
      have hh : i<start+1+qs.length := by simp at hhi; omega
      have ht := ih ok.2 hi hh
      have he : i-start=(i-(start+1))+1 := by omega
      simpa [boundAt,he,List.getElem?_cons_succ] using ht

theorem boundAt_cons_later (q : Bounds) (rs : List Bounds) (start i : ℕ)
    (h : start+1 ≤ i) : boundAt (q::rs) start i = boundAt rs (start+1) i := by
  have he : i-start=(i-(start+1))+1 := by omega
  simp [boundAt,he,List.getElem?_cons_succ]

theorem countRows_eq_length (ax : Axis) (start : ℕ) (rs : List Bounds) :
    countRows ax start rs =
    ((List.range' start rs.length).flatMap
       (fun i => rowValues ax i (boundAt rs start i))).length := by
  induction rs generalizing start with
  | nil => simp [countRows]
  | cons q qs ih =>
    simp only [countRows,List.length_cons,List.range'_succ,List.flatMap_cons,List.length_append]
    have hhead : boundAt (q::qs) start start=q := by simp [boundAt]
    rw [hhead,rowValues_length,ih]
    have ht :
        (List.range' (start+1) qs.length).flatMap
          (fun i => rowValues ax i (boundAt (q::qs) start i)) =
        (List.range' (start+1) qs.length).flatMap
          (fun i => rowValues ax i (boundAt qs (start+1) i)) := by
      apply List.flatMap_congr
      intro i hi
      simp only [List.mem_range'_1] at hi
      rw [boundAt_cons_later q qs start i hi.1]
    rw [ht]

/-- Proof-bearing compositional row segment; index range is implicit by length,
    so no duplicate or omission of a row can hide behind a claimed count. -/
structure CountedSegment (ax : Axis) (start len count : ℕ) where
  rows : List Bounds
  lengthEq : rows.length=len
  checked : rowsOK ax start rows=true
  countEq : countRows ax start rows=count

def CountedSegment.join {ax : Axis} {lo n m a b : ℕ}
    (x : CountedSegment ax lo n a) (y : CountedSegment ax (lo+n) m b) :
    CountedSegment ax lo (n+m) (a+b) where
  rows := x.rows++y.rows
  lengthEq := by simp [x.lengthEq,y.lengthEq]
  checked := by rw [rowsOK_append,x.lengthEq,x.checked,y.checked]; rfl
  countEq := by rw [countRows_append,x.lengthEq,x.countEq,y.countEq]

theorem CountedSegment.at {ax : Axis} {len ct : ℕ} (s : CountedSegment ax 1 len ct)
    (i : ℕ) (hl : 1 ≤ i) (hh : i ≤ len) :
    bracketOK (rowMap ax i) 10000000000000000001 10001000000000000000
       (rowFirst ax) (boundAt s.rows 1 i).lo (boundAt s.rows 1 i).hi=true := by
  apply rowsOK_at s.checked hl
  rw [s.lengthEq]
  omega

theorem CountedSegment.length_values {ax : Axis} {len ct : ℕ}
    (s : CountedSegment ax 1 len ct) :
    ((List.range' 1 len).flatMap
       (fun i => rowValues ax i (boundAt s.rows 1 i))).length = ct := by
  have h := (countRows_eq_length ax 1 s.rows).symm
  rw [s.countEq,s.lengthEq] at h
  exact h

/-- Cardinality sandwich: strict reverse-verified tree, subset of mathematically
    exhaustive values, same length. No forward rank checking or extra axiom. -/
theorem counted_complete (t : RankTree) (out : State)
    (reverse : ReverseTree 10000000000000000001 10001000000000000000 t)
    (size : t.size=343536) (checked : t.scanTree .empty=some out)
    (b : CountedSegment .b 1 6309 341212) (a : CountedSegment .a 1 6309 2324) :
    ∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      (∀ n,n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ Powerful n) ∧
      (∀ x y z, 10000000000000000001≤x → z≤10001000000000000000 →
        NextPowerful x y → NextPowerful y z → x+z≠2*y) := by
  let xs := t.flatten
  let ys := values 6309 6309 (boundAt b.rows 1) (boundAt a.rows 1)
  have hxs : xs.length=343536 := by rw [←RankTree.size_eq_length]; exact size
  have hys : ys.length=343536 := by
    simp only [ys,values,List.length_append,rowsB,rowsA]
    change ((List.range' 1 6309).flatMap (fun i=>rowValues .b i (boundAt b.rows 1 i))).length +
      ((List.range' 1 6309).flatMap (fun i=>rowValues .a i (boundAt a.rows 1 i))).length=343536
    rw [b.length_values,a.length_values]
  have hmem := mem_values_iff
    (L:=10000000000000000001) (U:=10001000000000000000) (A:=6309) (B:=6309)
    (rb:=boundAt b.rows 1) (ra:=boundAt a.rows 1)
    (by decide : 0<10000000000000000001)
    (by decide +kernel : 10001000000000000000<point (6309+1) (6309+1))
    (fun i lo hi => b.at i lo hi) (fun i lo hi => a.at i lo hi)
  have hscan : scan .empty xs=some out := by
    rw [←RankTree.scan_eq]
    exact checked
  have hsorted := scan_strict hscan
  have hsub : xs.toFinset ⊆ ys.toFinset := by
    intro n hn
    simp only [List.mem_toFinset] at hn ⊢
    exact (hmem n).mpr (reverse.sound hn)
  have hcard : ys.toFinset.card ≤ xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup hsorted.nodup,hxs,←hys]
    exact List.toFinset_card_le ys
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have complete : ∀ n,n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ Powerful n := by
    intro n
    rw [←List.mem_toFinset,heq,List.mem_toFinset]
    exact hmem n
  exact ⟨xs,hxs,hsorted,complete,no_consecutive_ap_of_complete complete hscan⟩

theorem counted_original_nth (t : RankTree) (out : State)
    (reverse : ReverseTree 10000000000000000001 10001000000000000000 t)
    (size : t.size=343536) (checked : t.scanTree .empty=some out)
    (b : CountedSegment .b 1 6309 341212) (a : CountedSegment .a 1 6309 2324) :
    (∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      ∀ n, n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ OfficialPowerful n) ∧
    ∀ k : ℕ, 10000000000000000001 ≤ Nat.nth OfficialPowerful k →
      Nat.nth OfficialPowerful (k+2) ≤ 10001000000000000000 →
      Nat.nth OfficialPowerful k + Nat.nth OfficialPowerful (k+2) ≠
        2*Nat.nth OfficialPowerful (k+1) := by
  obtain ⟨xs,hcount,hsorted,hmem,hno⟩ := counted_complete t out reverse size checked b a
  constructor
  · exact ⟨xs,hcount,hsorted,fun n=>by simpa [official_iff] using hmem n⟩
  · intro k hlo hhi
    exact hno _ _ _ hlo hhi (official_nth_next k) (official_nth_next (k+1))

#print axioms counted_complete
#print axioms counted_original_nth
end Erdos938Finite
