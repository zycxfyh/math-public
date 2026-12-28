/- NCI height-three: prove complete scheduling of a finite list of
   contributions by native List.Perm and strong induction on list length.
   Imports independently accepted Height3Core local lemmas. No Mathlib. -/
import Init
import Height3Core

set_option autoImplicit false

namespace NCIHeight3

/-- Every prefix (including the empty and full prefixes) respects capacity. -/
def PrefixBounded (cap q : Int) (xs : List Int) : Prop :=
  ∀ k : Nat, k ≤ xs.length →
    0 ≤ q + (xs.take k).sum ∧ q + (xs.take k).sum ≤ cap

/-- Strong induction lemma with a fixed length measure; no state search. -/
theorem scheduleByLength (cap : Int) (hcap : 0 ≤ cap) (n : Nat) :
    ∀ (q : Int) (xs : List Int),
      xs.length = n → 0 ≤ q → q ≤ cap →
      (∀ t ∈ xs, -1 ≤ t ∧ t ≤ cap) →
      xs.sum = cap-q →
      ∃ ys : List Int, xs.Perm ys ∧ PrefixBounded cap q ys ∧ q+ys.sum=cap := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q xs hlen hq0 hq1 hb hsum
    by_cases hnil : xs = []
    · subst xs
      refine ⟨[], List.Perm.refl [], ?_, ?_⟩
      · intro k hk
        have hz : k=0 := by simpa using hk
        subst k
        simpa using And.intro hq0 hq1
      · simp at hsum ⊢
        omega
    · have hchoice := nextGreedyChoice (cap+1) q xs
        (by omega) hq0 (by omega)
        (by
          intro t ht
          have hh := hb t ht
          omega)
        (by omega) hnil
      have hnext : ∃ t ∈ xs, 0 ≤ q+t ∧ q+t ≤ cap := by
        rcases hchoice with ⟨t, ht, ht0, ht1⟩ | ⟨hqpos, ht⟩
        · exact ⟨t, ht, by omega, by omega⟩
        · exact ⟨-1, ht, by omega, by omega⟩
      obtain ⟨t, ht, hlow, hhigh⟩ := hnext
      -- Move exactly this occurrence to the head; native List.Perm preserves multiplicity.
      obtain ⟨pref, suff, heq, _⟩ := List.eq_append_cons_of_mem ht
      let rest := pref ++ suff
      have hp : xs.Perm (t :: rest) := by
        rw [heq]
        exact List.perm_middle
      have hlt : rest.length < n := by
        have hplen := hp.length_eq
        simp only [List.length_cons] at hplen
        omega
      have hrestBound : ∀ u ∈ rest, -1 ≤ u ∧ u ≤ cap := by
        intro u hu
        exact hb u (hp.mem_iff.mpr (List.mem_cons_of_mem t hu))
      have hrestSum : rest.sum = cap-(q+t) := by
        have hxs : xs.sum = t+rest.sum := by
          rw [heq]
          simp only [rest, List.sum_append_int, List.sum_cons]
          omega
        omega
      obtain ⟨ys, hperm, hpref, hfinal⟩ :=
        ih rest.length hlt (q+t) rest rfl hlow hhigh hrestBound hrestSum
      refine ⟨t::ys, hp.trans (List.Perm.cons t hperm), ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa using And.intro hq0 hq1
        | succ k =>
          have hle : k ≤ ys.length := by
            simp only [List.length_cons] at hk
            omega
          have hbound := hpref k hle
          simp only [List.take_succ_cons, List.sum_cons]
          omega
      · simp only [List.sum_cons]
        omega

/-- Full greedy scheduling lemma, for arbitrary finite lists and integer capacity. -/
theorem greedySchedule (cap q : Int) (xs : List Int)
    (hcap : 0 ≤ cap) (hq0 : 0 ≤ q) (hq1 : q ≤ cap)
    (hb : ∀ t ∈ xs, -1 ≤ t ∧ t ≤ cap)
    (hsum : xs.sum = cap-q) :
    ∃ ys : List Int, xs.Perm ys ∧ PrefixBounded cap q ys ∧ q+ys.sum=cap :=
  scheduleByLength cap hcap xs.length q xs rfl hq0 hq1 hb hsum

#print axioms scheduleByLength
#print axioms greedySchedule

end NCIHeight3
