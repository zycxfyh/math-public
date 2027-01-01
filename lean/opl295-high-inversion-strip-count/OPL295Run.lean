/- Static OPL295: a finite pigeonhole lemma for contiguous unmarked runs.
   This version uses the number B of marked positions. The sharper paper
   bound uses the number of marked runs instead, and is not asserted here. -/
import Init.Data.List.TakeDrop
import Init.Omega

namespace OPL295

theorem all_false_eq_replicate (l : List Bool) (h : true ∉ l) :
    l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · have ht : true ∉ bs := by
        intro hb
        exact h (by simp [hb])
      change false :: bs = false :: List.replicate bs.length false
      exact congrArg (List.cons false) (ih ht)
    · exact (h (by simp)).elim

theorem false_prefix_or_hit (l : List Bool) (L : Nat) (hlen : L ≤ l.length) :
    (∃ s, l = List.replicate L false ++ s) ∨
    (∃ p s, l = p ++ (true :: s) ∧ p.length + 1 ≤ L) := by
  have htlen : (l.take L).length = L := by
    simp [List.length_take,Nat.min_eq_left hlen]
  by_cases ht : true ∈ l.take L
  · obtain ⟨p,q,he⟩ := List.append_of_mem ht
    refine Or.inr ⟨p,q ++ l.drop L,?_,?_⟩
    · calc
        l = l.take L ++ l.drop L := (List.take_append_drop L l).symm
        _ = p ++ (true :: (q ++ l.drop L)) := by
          rw [he]
          simp [List.append_assoc]
    · have hh := congrArg List.length he
      simp only [htlen,List.length_append,List.length_cons] at hh
      omega
  · have hr := all_false_eq_replicate (l.take L) ht
    rw [htlen] at hr
    exact Or.inl ⟨l.drop L,by
      calc
        l = l.take L ++ l.drop L := (List.take_append_drop L l).symm
        _ = List.replicate L false ++ l.drop L := by rw [hr]⟩

/-- B marked positions in a word of length at least (B+1)L
    force L consecutive unmarked positions. -/
theorem false_run (l : List Bool) (L B : Nat)
    (hb : (l.filter id).length ≤ B)
    (hn : (B+1)*L ≤ l.length) :
    ∃ p s, l = p ++ List.replicate L false ++ s := by
  induction B generalizing l with
  | zero =>
    have hlen : L ≤ l.length := by simpa using hn
    rcases false_prefix_or_hit l L hlen with ⟨s,hs⟩ | ⟨p,s,hs,_⟩
    · exact ⟨[],s,by simpa using hs⟩
    · rw [hs] at hb
      simp [List.filter_cons] at hb <;> omega
  | succ B ih =>
    have hm : L ≤ (B+1+1)*L := by
      simpa only [Nat.one_mul] using
        (Nat.mul_le_mul_right L (show 1 ≤ B+1+1 by omega))
    have hlen : L ≤ l.length := by omega
    rcases false_prefix_or_hit l L hlen with ⟨s,hs⟩ | ⟨p,s,hs,hp⟩
    · exact ⟨[],s,by simpa using hs⟩
    · have hb' : (s.filter id).length ≤ B := by
        rw [hs] at hb
        simp [List.filter_cons] at hb
        omega
      have hn' : (B+1)*L ≤ s.length := by
        have he := congrArg List.length hs
        simp only [List.length_append,List.length_cons] at he
        have hsum : (B+1)*L+L ≤ l.length := by
          simpa only [Nat.add_mul,Nat.one_mul] using hn
        omega
      obtain ⟨a,b,hab⟩ := ih s hb' hn'
      exact ⟨p ++ (true :: a),b,by
        rw [hs,hab]
        simp [List.append_assoc]⟩

end OPL295
