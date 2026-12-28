import DenseRowDraft
import Mathlib.Data.Nat.Nth
namespace Erdos938Finite

/-- Logical predicate of FormalConjecturesForMathlib/Data/Nat/Full.lean
    at k=2, including zero. No import of the unsolved Erdős theorem. -/
def OfficialPowerful (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^2 ∣ n

theorem official_iff (n : ℕ) : OfficialPowerful n ↔ Powerful n := by
  constructor
  · intro h p hp hd
    by_cases hn : n=0
    · simp [hn]
    · exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem official_infinite : (Set.ofPred OfficialPowerful).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨point (n+1) 1,?_,?_⟩
  · exact (official_iff _).mpr (point_powerful (by omega) (by decide))
  · simp [point,pow_two]
    nlinarith

theorem official_nth_next (n : ℕ) :
    NextPowerful (Nat.nth OfficialPowerful n) (Nat.nth OfficialPowerful (n+1)) := by
  refine ⟨(official_iff _).mp (Nat.nth_mem_of_infinite official_infinite n),
    (official_iff _).mp (Nat.nth_mem_of_infinite official_infinite (n+1)),
    Nat.nth_strictMono official_infinite (by omega),?_⟩
  intro t ht h1 h2
  exact h1.not_ge (Nat.le_nth_of_lt_nth_succ h2 ((official_iff _).mpr ht))

/-- Finite wholly-internal result in the exact native nth sequence semantics. -/
theorem original_nth_interval_result (cert : Interval938Certificate) :
    (∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      ∀ n, n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ OfficialPowerful n) ∧
    ∀ k : ℕ, 10000000000000000001 ≤ Nat.nth OfficialPowerful k →
      Nat.nth OfficialPowerful (k+2) ≤ 10001000000000000000 →
      Nat.nth OfficialPowerful k + Nat.nth OfficialPowerful (k+2) ≠
        2 * Nat.nth OfficialPowerful (k+1) := by
  obtain ⟨xs,hcount,hsorted,hmem,hno⟩ := ranked_interval_result cert
  constructor
  · exact ⟨xs,hcount,hsorted,fun n => by simpa [official_iff] using hmem n⟩
  · intro k hlo hhi
    exact hno _ _ _ hlo hhi (official_nth_next k) (official_nth_next (k+1))

#print axioms official_iff
#print axioms official_nth_next
#print axioms original_nth_interval_result
end Erdos938Finite
