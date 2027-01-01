/- OPL295 Stage4 rank partition: isolated (unmarked) values have
   literal reversal ranks in a permutation of the zero-based range. -/
import OPL295Charge
import Init.Data.List.Nat.Range

open scoped List
namespace OPL295

theorem isolated_order (p : List Nat) (x : Nat) (s : List Nat)
    (hn : (p ++ x :: s).Nodup)
    (hx : mark (p ++ x :: s) x = false) :
    (∀ a ∈ p, x < a) ∧ (∀ b ∈ s, b < x) := by
  constructor
  · intro a ha
    have hne := (List.nodup_append.mp hn).2.2 a ha x (by simp)
    by_cases h : a < x
    · have hh : [a,x] <+ p ++ x :: s :=
        (List.singleton_sublist.mpr ha).append
          (List.singleton_sublist.mpr (by simp))
      exact (Bool.false_ne_true (hx.symm.trans
        (inc_pair_marked (p ++ x :: s) a x h hh).2)).elim
    · omega
  · intro b hb
    have hnt := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    have hne : x ≠ b := fun h => hnt (h.symm ▸ hb)
    by_cases h : x < b
    · have hh : [x,b] <+ p ++ x :: s :=
        ((List.singleton_sublist.mpr hb).cons_cons x).trans
          (List.sublist_append_right p _)
      exact (Bool.false_ne_true (hx.symm.trans
        (inc_pair_marked (p ++ x :: s) x b h hh).1)).elim
    · omega

/-- The suffix of an unmarked entry x is a permutation of exactly the
    ranks 0,...,x−1. In particular x equals the suffix length. -/
theorem isolated_suffix_perm (p : List Nat) (x : Nat) (s : List Nat) (n : Nat)
    (hp : List.Perm (p ++ x :: s) (List.range n))
    (hx : mark (p ++ x :: s) x = false) :
    List.Perm s (List.range x) := by
  have hn := List.nodup_range.perm hp.symm
  have horder := isolated_order p x s hn hx
  have hxN : x < n := List.mem_range.mp (hp.mem_iff.mp (by simp))
  have hsN := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  apply (List.perm_ext_iff_of_nodup hsN List.nodup_range).mpr
  intro a
  constructor
  · intro ha
    exact List.mem_range.mpr (horder.2 a ha)
  · intro ha
    have hax := List.mem_range.mp ha
    have han : a < n := by omega
    have hall := hp.mem_iff.mpr (List.mem_range.mpr han)
    rcases List.mem_append.mp hall with haP | haS
    · have h := horder.1 a haP
      omega
    · rcases List.mem_cons.mp haS with h | h
      · omega
      · exact h

theorem isolated_rank (p : List Nat) (x : Nat) (s : List Nat) (n : Nat)
    (hp : List.Perm (p ++ x :: s) (List.range n))
    (hx : mark (p ++ x :: s) x = false) :
    x = s.length := by
  simpa using (isolated_suffix_perm p x s n hp hx).length_eq.symm

/-- Every contiguous unmarked block is the reversed consecutive
    rank interval beginning at the suffix length. -/
theorem isolated_block_rank (p b s : List Nat) (n : Nat)
    (hp : List.Perm (p ++ b ++ s) (List.range n))
    (hb : ∀ x ∈ b, mark (p ++ b ++ s) x = false) :
    b = (List.range' s.length b.length).reverse := by
  induction b generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hPerm : List.Perm (p ++ x :: (xs ++ s)) (List.range n) := by
      simpa [List.append_assoc] using hp
    have hx : mark (p ++ x :: (xs ++ s)) x = false := by
      simpa [List.append_assoc] using hb x (by simp)
    have hxrank := isolated_rank p x (xs ++ s) n hPerm hx
    have hxrank' : x = s.length + xs.length := by
      simpa [Nat.add_comm] using hxrank
    have hp' : List.Perm ((p ++ [x]) ++ xs ++ s) (List.range n) := by
      simpa [List.append_assoc] using hp
    have hb' : ∀ a ∈ xs, mark ((p ++ [x]) ++ xs ++ s) a = false := by
      intro a ha
      simpa [List.append_assoc] using hb a (by simp [ha])
    have hxs := ih (p ++ [x]) hp' hb'
    calc
      x :: xs = (s.length+xs.length) :: (List.range' s.length xs.length).reverse :=
        by rw [← hxrank',← hxs]
      _ = (List.range' s.length (xs.length+1)).reverse := by
        simp [List.range'_1_concat,List.reverse_append]

theorem isolated_block_suffix (p b s : List Nat) (n : Nat)
    (hp : List.Perm (p ++ b ++ s) (List.range n))
    (hb : ∀ x ∈ b, mark (p ++ b ++ s) x = false)
    (hne : b ≠ []) :
    List.Perm s (List.range s.length) := by
  induction b generalizing p with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    by_cases hxs : xs = []
    · subst xs
      have hp' : List.Perm (p ++ x :: s) (List.range n) := by
        simpa [List.append_assoc] using hp
      have hx : mark (p ++ x :: s) x = false := by
        simpa [List.append_assoc] using hb x (by simp)
      have h := isolated_suffix_perm p x s n hp' hx
      have he : x = s.length := by simpa using h.length_eq.symm
      rwa [he] at h
    · have hp' : List.Perm ((p ++ [x]) ++ xs ++ s) (List.range n) := by
        simpa [List.append_assoc] using hp
      have hb' : ∀ a ∈ xs, mark ((p ++ [x]) ++ xs ++ s) a = false := by
        intro a ha
        simpa [List.append_assoc] using hb a (by simp [ha])
      exact ih (p ++ [x]) hp' hb' hxs

/-- Literal rank partition of a permutation around a nonempty
    contiguous unmarked block. -/
theorem isolated_rank_partition (p b s : List Nat) (n : Nat)
    (hp : List.Perm (p ++ b ++ s) (List.range n))
    (hb : ∀ x ∈ b, mark (p ++ b ++ s) x = false)
    (hne : b ≠ []) :
    List.Perm p (List.range' (s.length+b.length) p.length) ∧
      b = (List.range' s.length b.length).reverse ∧
      List.Perm s (List.range s.length) := by
  have hblock := isolated_block_rank p b s n hp hb
  have hS := isolated_block_suffix p b s n hp hb hne
  have hB : List.Perm b (List.range' s.length b.length) := by
    have hm : List.Perm b (List.range' s.length b.length).reverse := by
      simpa only [← hblock] using (List.Perm.refl b)
    exact hm.trans (List.reverse_perm _)
  have hlow : List.Perm (b ++ s) (List.range (s.length+b.length)) := by
    have hRange : List.range (s.length+b.length) =
        List.range s.length ++ List.range' s.length b.length := by
      rw [List.range_add, ← List.range'_eq_map_range]
    rw [hRange]
    exact List.perm_append_comm.trans (hS.append hB)
  have hP : List.Perm (p ++ List.range (s.length+b.length)) (List.range n) :=
    (hlow.symm.append_left p).trans (by simpa [List.append_assoc] using hp)
  have hlen : s.length+b.length+p.length=n := by
    have hh := hp.length_eq
    simp at hh
    omega
  have hRange : List.range n =
      List.range (s.length+b.length) ++ List.range' (s.length+b.length) p.length := by
    rw [← hlen,List.range_add, ← List.range'_eq_map_range]
  have hBoth : List.Perm (p ++ List.range (s.length+b.length))
      (List.range' (s.length+b.length) p.length ++ List.range (s.length+b.length)) := by
    rw [hRange] at hP
    exact hP.trans List.perm_append_comm
  exact ⟨(List.perm_append_right_iff _).mp hBoth,hblock,hS⟩

end OPL295
