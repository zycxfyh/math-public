import RankedCertificateDraft

namespace Erdos938Finite

/-- A tiny typed axis selector for the two disjoint hyperbola partitions. -/
inductive Axis where
  | b
  | a

def rowMap : Axis → ℕ → ℕ → ℕ
  | .b,i,x => point x i
  | .a,i,x => point i x

def rowFirst : Axis → ℕ
  | .b => 1
  | .a => 6310

def rowValues : Axis → ℕ → Bounds → List ℕ
  | .b,i,q => bValues i q
  | .a,i,q => aValues 6309 i q

structure CheckedRow (t : RankTree) (axis : Axis) where
  idx : ℕ
  bounds : Bounds
  ranks : List ℕ
  bracket : bracketOK (rowMap axis idx) 10000000000000000001
    10001000000000000000 (rowFirst axis) bounds.lo bounds.hi=true
  forward : rankOK t (rowValues axis idx bounds) ranks=true

/-- Check all row indices exactly once, in order 1..6309. No omitted last
    row, repeated index, or gapped list can satisfy this chain. -/
def denseOK {t : RankTree} {axis : Axis} : List (CheckedRow t axis) → ℕ → Bool
  | [],lo => decide (lo=6310)
  | r::rs,lo => decide (r.idx=lo ∧ lo≤6309) && denseOK rs (lo+1)

theorem dense_get {t : RankTree} {axis : Axis} {rs : List (CheckedRow t axis)}
    {lo i : ℕ} (ok : denseOK rs lo=true) (hl : lo ≤ i) (hh : i ≤ 6309) :
    ∃ r,rs[i-lo]?=some r ∧ r.idx=i := by
  induction rs generalizing lo with
  | nil =>
    have e : lo=6310 := by simpa [denseOK] using ok
    omega
  | cons r rs ih =>
    simp only [denseOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases eq : i=lo
    · subst i
      exact ⟨r,by simp,ok.1.1⟩
    · obtain ⟨hit,hget,hidx⟩ := ih ok.2 (show lo+1 ≤ i by omega)
      have e : i-lo = (i-(lo+1))+1 := by omega
      refine ⟨hit,?_,hidx⟩
      rw [e,List.getElem?_cons_succ]
      exact hget

def rowAt {t : RankTree} {axis : Axis} (rs : List (CheckedRow t axis)) (i : ℕ) : Bounds :=
  ((rs[i-1]?).map CheckedRow.bounds).getD ⟨0,0⟩

theorem row_spec {t : RankTree} {axis : Axis} {rs : List (CheckedRow t axis)} {i : ℕ}
    (ok : denseOK rs 1=true) (hl : 1 ≤ i) (hh : i ≤ 6309) :
    bracketOK (rowMap axis i) 10000000000000000001
      10001000000000000000 (rowFirst axis) (rowAt rs i).lo (rowAt rs i).hi=true ∧
    ∃ ranks,rankOK t (rowValues axis i (rowAt rs i)) ranks=true := by
  obtain ⟨r,hget,hidx⟩ := dense_get ok hl hh
  have hb : rowAt rs i=r.bounds := by simp [rowAt,hget]
  rw [hb]
  exact ⟨by simpa [hidx] using r.bracket,⟨r.ranks,by simpa [hidx] using r.forward⟩⟩

theorem scan_node {l r : RankTree} {m : ℕ} {s u v : State}
    (hl : l.scanTree s=some u) (hr : r.scanTree u=some v) :
    (RankTree.node m l r).scanTree s=some v := by
  simp [RankTree.scanTree,hl,hr]

theorem rank_join_take_drop {t : RankTree} {vs is : List ℕ} {n : ℕ}
    (head : rankOK t (vs.take n) (is.take n)=true)
    (tail : rankOK t (vs.drop n) (is.drop n)=true) :
    rankOK t vs is=true := by
  simpa only [List.take_append_drop] using rank_append head tail

/-- Exact constructor, requiring proof-bearing leaves and every indexed row.
    There is no implicit assumption that a list has all row indices. -/
def assemble (t : RankTree) (bs : List (CheckedRow t .b)) (as : List (CheckedRow t .a))
    (hb : denseOK bs 1=true) (ha : denseOK as 1=true)
    (reverse : ReverseTree 10000000000000000001 10001000000000000000 t)
    (count : t.size=343536) (out : State) (checked : t.scanTree .empty=some out) :
    Interval938Certificate where
  tree := t
  rb := rowAt bs
  ra := rowAt as
  bBounds b lo hi := (row_spec hb lo hi).1
  aBounds a lo hi := (row_spec ha lo hi).1
  forwardB b hm := by
    have h : 1≤b ∧ b≤6309 := by
      simp only [rowsB,List.mem_range'_1] at hm
      omega
    exact (row_spec hb h.1 h.2).2
  forwardA a hm := by
    have h : 1≤a ∧ a≤6309 := by
      simp only [rowsA,List.mem_range'_1] at hm
      omega
    exact (row_spec ha h.1 h.2).2
  reverse := reverse
  count := count
  out := out
  orderedAndAPFree := checked

end Erdos938Finite
