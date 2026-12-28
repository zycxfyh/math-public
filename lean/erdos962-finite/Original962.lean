import Lean962Data.Result

namespace Erdos962Finite.Original
open Erdos962Finite.Data

-- The public reference predicate and its bounded greatest parameter, copied
-- in logical form from FormalConjectures/ErdosProblems/962.lean.
def Erdos962Prop (n k : ℕ) : Prop :=
  ∃ m ≤ n, ∀ i ∈ Set.Icc (1 : ℕ) k,
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧ p ∣ (m+i)

noncomputable def k (n : ℕ) : ℕ := open scoped Classical in
  Nat.findGreatest (Erdos962Prop n) n

theorem greatest_eq (n : ℕ) : k n = greatestK n := by
  classical
  have h : Erdos962Prop n = (fun r => ∃ m ≤ n, Good m r) :=
    funext fun r => propext (original_def_equiv n r).symm
  simp only [k, greatestK, h]

theorem original_k_finite : k 10000000 = 209 :=
  (greatest_eq 10000000).trans finiteGreatest

theorem original_unique :
    ∀ m, (m ≤ 10000000 ∧ ∀ i ∈ Set.Icc (1 : ℕ) 209,
      ∃ p : ℕ, Nat.Prime p ∧ 209 < p ∧ p ∣ (m+i)) ↔ m = 9176328 := by
  intro m
  have h : Good m 209 ↔ (∀ i ∈ Set.Icc (1 : ℕ) 209,
      ∃ p : ℕ, Nat.Prime p ∧ 209 < p ∧ p ∣ (m+i)) := by
    constructor
    · intro hg i hi
      exact hg i hi.1 hi.2
    · intro hg i h1 h2
      exact hg i ⟨h1,h2⟩
  rw [← h]
  exact exactUnique m

theorem original_no_above : ∀ r > 209, ¬ Erdos962Prop 10000000 r :=
  fun r hr h => upper r hr ((original_def_equiv 10000000 r).mpr h)

noncomputable def originalStarts (r : ℕ) : Finset ℕ := open scoped Classical in
  (Finset.range 10000001).filter (fun m =>
     ∀ i ∈ Set.Icc (1 : ℕ) r,
        ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ (m+i))

theorem originalStarts_eq (r : ℕ) (hr : 190 ≤ r) :
    originalStarts r = chainStarts r full := by
  classical
  ext m
  have h : Good m r ↔ (∀ i ∈ Set.Icc (1 : ℕ) r,
      ∃ p : ℕ, Nat.Prime p ∧ r < p ∧ p ∣ (m+i)) := by
    constructor
    · intro hg i hi
      exact hg i hi.1 hi.2
    · intro hg i h1 h2
      exact hg i ⟨h1,h2⟩
  simp only [originalStarts, Finset.mem_filter, Finset.mem_range, ← h]
  rw [show m < 10000001 ↔ m ≤ 10000000 by omega]
  exact finiteCountsExact r hr m

theorem original_histogram :
    (List.range' 190 21).map (fun r => (originalStarts r).card) =
      [157,114,107,65,61,57,53,13,12,11,10,9,8,7,6,5,4,3,2,1,0] := by
  trans histogram full
  · unfold histogram
    apply List.map_congr_left
    intro r hr
    have hr' : 190 ≤ r := by
      obtain ⟨j,hj,heq⟩ := List.mem_range'.mp hr
      omega
    rw [originalStarts_eq r hr']
  · exact exactHistogram

#print axioms original_k_finite
#print axioms original_unique
#print axioms original_no_above
#print axioms original_histogram
end Erdos962Finite.Original
