/- NEW, UNCOMPILED. Independent ingress and proof controls. -/
import Q11Refinement
namespace Zelinsky.NineDraft
open Zelinsky Finset

/-- The disallowed-child proof obligation cannot simply be deleted:
actual exact one-prime tail q=7 has P=15,B=16,g=9. -/
theorem partial_head_negative_control :
    PrimeTail 5 [7] ∧ Gap 15 16 9 [7] ∧
    7∈fastCandidates 9 5 15 16 1 ∧
    fastEmpty 9 0 7 (15*7) (16*(7-1))=false ∧
    7∉([] : List ℕ) := by
  refine ⟨by norm_num [PrimeTail],by norm_num [Gap,complementProd],?_,?_,by simp⟩
  · decide +kernel
  · decide +kernel

#print axioms partial_head_negative_control
#print axioms head_mem_of_partial_closed
#print axioms p3q11_prefix_refinement
#print axioms nine_prime_remaining_refined
#print axioms q11_19
#print axioms q11_13_29
#print axioms q11_17_29
end Zelinsky.NineDraft
