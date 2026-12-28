import BaseResult
import TailRootG3Q13
import TailRootG3Q17
import TailRootG3Q19
import TailRootG3Q23
import TailRootG3Q29
import TailRootG3Q31
import TailRootG5Q11
import TailRootG5Q17
import TailRootG5Q23
import TailRootG5Q29
namespace Zelinsky.NineDraft
open Finset
theorem verifiedTail : P3TailRoots :=
  ⟨tailRootG3Q13,tailRootG3Q17,tailRootG3Q19,tailRootG3Q23,tailRootG3Q29,tailRootG3Q31,tailRootG5Q11,tailRootG5Q17,tailRootG5Q23,tailRootG5Q29⟩

/-- Original conjecture's only remaining nine-factor counterexample supports
    begin (3,5), or (3,7)/(3,11) with gap exactly 3. This is a reduction,
    not a claim that those remaining branches have counterexamples. -/
theorem nine_prime_remaining (n : ℕ) (hn : PrimitiveNonDeficient n)
    (nine : n.primeFactors.card=9)
    (bad : ¬ ∃ p∈n.primeFactors,
      p^(n.factorization p+1)<2*∏ q∈n.primeFactors,q) :
    ∃ p a : Powers 8, value p a=n ∧ StrictMono p ∧
      (∀ i,p i∈n.primeFactors) ∧ (∀ q∈n.primeFactors,∃ i,p i=q) ∧
      p 0=3 ∧ (p 1=5 ∨ ((p 1=7 ∨ p 1=11) ∧ supportGap p=3)) :=
  original_remaining_from_roots n hn nine bad verifiedBase verifiedTail

theorem p3_tail_exact_restriction (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (h0 : p 0=3)
    (hg : twiceComplement p<radical p) (hsmall : 2*supportGap p<p 0+8)
    (h1 : 7≤p 1) :
    supportGap p=3 ∧ (p 1=7 ∨ p 1=11) :=
  p3_tail_from_ten p hp inc h0 hg hsmall h1 verifiedTail

#print axioms nine_prime_remaining
#print axioms p3_tail_exact_restriction
end Zelinsky.NineDraft
