import BaseRootG1
import BaseRootG3
import BaseRootG5
namespace Zelinsky.NineDraft
open Finset
def verifiedBase : Pmin5Roots := ⟨baseRootG1,baseRootG3,baseRootG5⟩

/-- Exactly nine distinct prime factors, 3 absent. Actual original sigma
    inequality with full exponents; no dependence on the ten p3-tail roots. -/
theorem nine_prime_without_three (n : ℕ)
    (hn : PrimitiveNonDeficient n) (nine : n.primeFactors.card=9)
    (hn3 : 3∉n.primeFactors) :
    ∃ p∈n.primeFactors, p^(n.factorization p+1)<2*∏ q∈n.primeFactors,q :=
  original_no_three_if_base_roots n hn nine hn3 verifiedBase
#print axioms nine_prime_without_three
end Zelinsky.NineDraft
