/- OPL295 Stage4: construct the genuine replacement permutation from
   a supplied nonempty unmarked rank block. Global counting remains separate. -/
import OPL295RankSplit
import OPL295Decode

open scoped List
namespace OPL295

def addRanks (a : Nat) (l : List Nat) : List Nat := l.map (fun x => a+x)

theorem filter_addRanks (a x : Nat) (l : List Nat) :
    ((addRanks a l).filter (fun y => decide (a+x < y))).length =
      (l.filter (fun y => decide (x < y))).length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change (((a+y) :: addRanks a ys).filter (fun z => decide (a+x < z))).length =
      ((y :: ys).filter (fun z => decide (x < z))).length
    have hEq : a+x < a+y ↔ x < y := by omega
    by_cases h : x < y <;> simp [hEq,h,ih]

theorem noninv_addRanks (a : Nat) (l : List Nat) :
    noninv (addRanks a l) = noninv l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ((addRanks a xs).filter (fun y => decide (a+x < y))).length +
      noninv (addRanks a xs) = (xs.filter (fun y => decide (x < y))).length + noninv xs
    rw [filter_addRanks,ih]

theorem avoid1324_addRanks (a : Nat) (l : List Nat) (h : Avoid1324 l) :
    Avoid1324 (addRanks a l) := by
  intro x y z w hxz hzy hyw hs
  have hmem : x ∈ addRanks a l := hs.mem (by simp)
  obtain ⟨v,_,hv⟩ := List.mem_map.mp hmem
  have hax : a ≤ x := by omega
  have ht : [x-a,y-a,z-a,w-a] <+ l := by
    simpa [addRanks,List.map_map,Function.comp_def,Nat.add_sub_cancel_left] using
      hs.map (fun t => t-a)
  exact h (x-a) (y-a) (z-a) (w-a) (by omega) (by omega) (by omega) ht

theorem avoid1324_subword {l q : List Nat} (h : Avoid1324 l) (hq : q <+ l) :
    Avoid1324 q := by
  intro a b c d hac hcb hbd hs
  exact h a b c d hac hcb hbd (hs.trans hq)

/-- Translate the existing first-minimum marker to any rank interval. -/
theorem marker_at (a m N : Nat) (hm : 1 ≤ m)
    (hlo : m-1 ≤ N) (hhi : N ≤ tri m) :
    ∃ tail : List Nat, List.Perm (a :: tail) (List.range' a m) ∧
      Avoid1324 (a :: tail) ∧ noninv (a :: tail) = N := by
  obtain ⟨l,hperm,hhead,havoid,hcount⟩ := marker_exists m N hm hlo hhi
  have hP : List.Perm (addRanks a l) (List.range' a m) := by
    rw [List.range'_eq_map_range]
    exact hperm.map (a + ·)
  have hH : (addRanks a l).head? = some a := by
    simp [addRanks,hhead]
  obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp hH
  have hA := avoid1324_addRanks a l havoid
  have hN : noninv (addRanks a l) = N := (noninv_addRanks a l).trans hcount
  rw [he] at hP hA hN
  exact ⟨tail,hP,hA,hN⟩

theorem rank_triple_descending (p b s : List Nat) (a m u : Nat)
    (hp : List.Perm p (List.range' (a+m) u))
    (hb : List.Perm b (List.range' a m))
    (hs : List.Perm s (List.range a)) :
    DescendingAcross p b ∧ DescendingAcross p s ∧ DescendingAcross b s := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    have h1 := (List.mem_range'_1.mp (hp.mem_iff.mp hx)).1
    have h2 := (List.mem_range'_1.mp (hb.mem_iff.mp hy)).2
    omega
  · intro x hx y hy
    have h1 := (List.mem_range'_1.mp (hp.mem_iff.mp hx)).1
    have h2 := List.mem_range.mp (hs.mem_iff.mp hy)
    omega
  · intro x hx y hy
    have h1 := (List.mem_range'_1.mp (hb.mem_iff.mp hx)).1
    have h2 := List.mem_range.mp (hs.mem_iff.mp hy)
    omega

theorem rank_triple_perm (p b s : List Nat) (a m u : Nat)
    (hp : List.Perm p (List.range' (a+m) u))
    (hb : List.Perm b (List.range' a m))
    (hs : List.Perm s (List.range a)) :
    List.Perm (p ++ b ++ s) (List.range (a+m+u)) := by
  let lo := List.range a
  let mid := List.range' a m
  let hi := List.range' (a+m) u
  have h : List.Perm (p ++ b ++ s) (hi ++ mid ++ lo) :=
    (hp.append hb).append hs
  have h1 : List.Perm (hi ++ mid ++ lo) (lo ++ (hi ++ mid)) :=
    List.perm_append_comm
  have h2 : List.Perm (lo ++ (hi ++ mid)) (lo ++ (mid ++ hi)) :=
    (show List.Perm (hi ++ mid) (mid ++ hi) from List.perm_append_comm).append_left lo
  have hRange1 : lo ++ mid = List.range (a+m) := by
    change List.range a ++ List.range' a m = List.range (a+m)
    rw [List.range_add,← List.range'_eq_map_range]
  have hRange2 : List.range (a+m) ++ hi = List.range (a+m+u) := by
    change List.range (a+m) ++ List.range' (a+m) u = List.range (a+m+u)
    symm
    rw [List.range_add,← List.range'_eq_map_range]
  have h3 : lo ++ (mid ++ hi) = List.range (a+m+u) := by
    rw [← List.append_assoc,hRange1,hRange2]
  rw [← h3]
  exact h.trans (h1.trans h2)

theorem descending_three_noninv (p b s : List Nat)
    (hpB : DescendingAcross p b)
    (hpS : DescendingAcross p s)
    (hbS : DescendingAcross b s) :
    noninv (p ++ b ++ s) = noninv p + noninv b + noninv s := by
  have hW : DescendingAcross (p ++ b) s := by
    intro x hx y hy
    rcases List.mem_append.mp hx with h | h
    · exact hpS x h y hy
    · exact hbS x h y hy
  rw [noninv_descending_append _ _ hW,noninv_descending_append _ _ hpB]

theorem descending_three_avoid (p b s : List Nat)
    (hpB : DescendingAcross p b) (hpS : DescendingAcross p s)
    (hbS : DescendingAcross b s)
    (hp : Avoid1324 p) (hb : Avoid1324 b) (hs : Avoid1324 s) :
    Avoid1324 (p ++ b ++ s) := by
  apply avoid1324_descending_append _ _ _ (avoid1324_descending_append p b hpB hp hb) hs
  intro x hx y hy
  rcases List.mem_append.mp hx with h | h
  · exact hpS x h y hy
  · exact hbS x h y hy

theorem unmarked_block_zero (p b s : List Nat)
    (hn : (p ++ b ++ s).Nodup)
    (hb : ∀ x ∈ b, mark (p ++ b ++ s) x = false) :
    noninv b = 0 := by
  apply noninv_rev_block
  intro x y hxy
  have hsub : b <+ p ++ b ++ s :=
    (List.sublist_append_right p b).trans (List.sublist_append_left _ s)
  have hN := (List.nodup_iff_pairwise_ne.mp (hsub.nodup hn)).forall_sublist hxy
  have hxm : x ∈ b := hxy.mem (by simp)
  by_cases h : x < y
  · have hm := (inc_pair_marked (p ++ b ++ s) x y h (hxy.trans hsub)).1
    exact (Bool.false_ne_true ((hb x hxm).symm.trans hm)).elim
  · omega

/-- Given exactly m−1 unmarked ranks in an actual avoiding permutation
    of length n, construct a permutation of length n+1 with precisely n
    extra noninversions, preserving avoidance. Return the boundary
    hypotheses needed by the independent local inverse theorem. -/
theorem rank_replacement_exists (p b s : List Nat) (n m : Nat)
    (hm : 2 ≤ m) (hlo : m-1 ≤ n) (hhi : n ≤ tri m)
    (hperm : List.Perm (p ++ b ++ s) (List.range n))
    (havoid : Avoid1324 (p ++ b ++ s))
    (hB : b.length = m-1)
    (hmark : ∀ x ∈ b, mark (p ++ b ++ s) x = false) :
    ∃ tail : List Nat, tail.length = m-1 ∧
      List.Perm (shift p ++ (s.length :: tail) ++ s) (List.range (n+1)) ∧
      Avoid1324 (shift p ++ (s.length :: tail) ++ s) ∧
      noninv (shift p ++ (s.length :: tail) ++ s) =
        noninv (p ++ b ++ s) + n ∧
      DescendingAcross (shift p) (s.length :: tail) ∧
      DescendingAcross (shift p) s ∧ DescendingAcross (s.length :: tail) s ∧
      (∀ y ∈ tail, s.length < y) ∧
      b = (List.range' s.length tail.length).reverse ∧
      noninv p ≤ noninv (p ++ b ++ s) := by
  have hne : b ≠ [] := by intro h; simp [h] at hB <;> omega
  obtain ⟨hP,hblock,hS⟩ := isolated_rank_partition p b s n hperm hmark hne
  have hOldB : List.Perm b (List.range' s.length b.length) := by
    have he : List.Perm b (List.range' s.length b.length).reverse := by
      simpa only [← hblock] using (List.Perm.refl b)
    exact he.trans (List.reverse_perm _)
  obtain ⟨hopB,hopS,hobS⟩ := rank_triple_descending p b s s.length b.length p.length hP hOldB hS
  obtain ⟨tail,hM,hMA,hMN⟩ := marker_at s.length m n (by omega) hlo hhi
  have htail : tail.length = m-1 := by
    have hh := hM.length_eq
    simp at hh
    omega
  have hnewP : List.Perm (shift p) (List.range' (s.length+m) p.length) := by
    have he : s.length+m = (s.length+b.length)+1 := by omega
    rw [he,List.range'_succ_left]
    simpa [shift,Nat.succ_eq_add_one] using hP.map Nat.succ
  obtain ⟨hnpB,hnpS,hnbS⟩ := rank_triple_descending (shift p)
    (s.length :: tail) s s.length m p.length hnewP hM hS
  have htotal : s.length+m+p.length = n+1 := by
    have hh := hperm.length_eq
    simp at hh
    omega
  have hperm' := rank_triple_perm (shift p) (s.length :: tail) s
    s.length m p.length hnewP hM hS
  rw [htotal] at hperm'
  have hpre : p <+ p ++ b ++ s :=
    (List.sublist_append_left p b).trans (List.sublist_append_left _ s)
  have hpost : s <+ p ++ b ++ s := List.sublist_append_right _ _
  have hpreA := avoid1324_subword havoid hpre
  have hpostA := avoid1324_subword havoid hpost
  have hshiftA : Avoid1324 (shift p) := by
    have he : shift p = addRanks 1 p := by simp [shift,addRanks,Nat.succ_eq_add_one,Nat.add_comm]
    rw [he]
    exact avoid1324_addRanks 1 p hpreA
  have havoid' := descending_three_avoid _ _ _ hnpB hnpS hnbS hshiftA hMA hpostA
  have hzero := unmarked_block_zero p b s (List.nodup_range.perm hperm.symm) hmark
  have hOldCount := descending_three_noninv p b s hopB hopS hobS
  have hNewCount := descending_three_noninv (shift p) (s.length :: tail) s hnpB hnpS hnbS
  have hN : noninv (shift p ++ (s.length :: tail) ++ s) =
        noninv (p ++ b ++ s) + n := by
    rw [noninv_shift,hMN] at hNewCount
    rw [hzero] at hOldCount
    omega
  have hMin : ∀ y ∈ tail, s.length < y := by
    intro y hy
    have hym : y ∈ s.length :: tail := by simp [hy]
    have hy' := (List.mem_range'_1.mp (hM.mem_iff.mp hym)).1
    have hnd : (s.length :: tail).Nodup :=
      (show (List.range' s.length m).Nodup from List.nodup_range').perm hM.symm
    have hne' : s.length ≠ y := fun he =>
      (List.nodup_cons.mp hnd).1 (he.symm ▸ hy)
    omega
  exact ⟨tail,htail,hperm',havoid',hN,hnpB,hnpS,hnbS,hMin,
    by simpa [hB,htail] using hblock,by omega⟩

end OPL295
