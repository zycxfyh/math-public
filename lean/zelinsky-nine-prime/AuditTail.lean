import TailResult
namespace Zelinsky.NineDraft
#check nine_prime_remaining
#check p3_tail_exact_restriction
#check nine_prime_without_three
#check original_counterexample_support
#print axioms nine_prime_remaining
#print axioms p3_tail_exact_restriction
#print axioms nine_prime_without_three
#print axioms original_counterexample_support
#print axioms checkedClosed_of_fast
#print axioms verifiedTail
#print axioms tailRootG3Q13
#print axioms tailRootG3Q17
#print axioms tailRootG3Q19
#print axioms tailRootG3Q23
#print axioms tailRootG3Q29
#print axioms tailRootG3Q31
#print axioms tailRootG5Q11
#print axioms tailRootG5Q17
#print axioms tailRootG5Q23
#print axioms tailRootG5Q29
example : ¬ Nat.gcd (3*7) (4*(7-1)) ∣ 5 := by decide +kernel
example : ¬ Nat.gcd (3*13) (4*(13-1)) ∣ 5 := by decide +kernel
example : ¬ Nat.gcd (3*19) (4*(19-1)) ∣ 5 := by decide +kernel
example : ¬ Nat.gcd (3*31) (4*(31-1)) ∣ 5 := by decide +kernel
-- A terminal solution is not rejected; a nonintegral forced solution is.
example : terminalCan 9 5 15 16 = true := by decide +kernel
example : terminalCan 8 5 15 16 = false := by decide +kernel
end Zelinsky.NineDraft
