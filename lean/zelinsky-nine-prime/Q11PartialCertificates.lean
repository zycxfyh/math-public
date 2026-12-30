/- NEW, UNCOMPILED. The only new numeric states are the 16 individually completed
   residual subtrees below. The original 13 closed roots are neither recomputed
   nor replaced. Existing Lean fastEmpty is the checked exact finite search,
   not a trusted external oracle. The 3 unresolved prefixes are deliberately
   absent from the emptiness declarations. -/
import ZelinskyRootProofsDraft
namespace Zelinsky.NineDraft
open Zelinsky
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem q11_third_candidates : fastCandidates 3 11 33 40 7 = [13,17,19,29,31,37] := by decide +kernel
theorem q11_13_fourth_candidates : fastCandidates 3 13 429 480 6 = [17,19,29,31,37,41,43,47] := by decide +kernel
theorem q11_17_fourth_candidates : fastCandidates 3 17 561 640 6 = [19,29,31,37,41,43,47] := by decide +kernel

theorem q11_19 : fastEmpty 3 6 19 627 720=true := by decide +kernel
theorem q11_29 : fastEmpty 3 6 29 957 1120=true := by decide +kernel
theorem q11_31 : fastEmpty 3 6 31 1023 1200=true := by decide +kernel
theorem q11_37 : fastEmpty 3 6 37 1221 1440=true := by decide +kernel
theorem q11_13_29 : fastEmpty 3 5 29 12441 13440=true := by decide +kernel
theorem q11_13_31 : fastEmpty 3 5 31 13299 14400=true := by decide +kernel
theorem q11_13_37 : fastEmpty 3 5 37 15873 17280=true := by decide +kernel
theorem q11_13_41 : fastEmpty 3 5 41 17589 19200=true := by decide +kernel
theorem q11_13_43 : fastEmpty 3 5 43 18447 20160=true := by decide +kernel
theorem q11_13_47 : fastEmpty 3 5 47 20163 22080=true := by decide +kernel
theorem q11_17_29 : fastEmpty 3 5 29 16269 17920=true := by decide +kernel
theorem q11_17_31 : fastEmpty 3 5 31 17391 19200=true := by decide +kernel
theorem q11_17_37 : fastEmpty 3 5 37 20757 23040=true := by decide +kernel
theorem q11_17_41 : fastEmpty 3 5 41 23001 25600=true := by decide +kernel
theorem q11_17_43 : fastEmpty 3 5 43 24123 26880=true := by decide +kernel
theorem q11_17_47 : fastEmpty 3 5 47 26367 29440=true := by decide +kernel

#print axioms q11_third_candidates
#print axioms q11_13_fourth_candidates
#print axioms q11_17_fourth_candidates
#print axioms q11_19
#print axioms q11_29
#print axioms q11_31
#print axioms q11_37
#print axioms q11_13_29
#print axioms q11_13_31
#print axioms q11_13_37
#print axioms q11_13_41
#print axioms q11_13_43
#print axioms q11_13_47
#print axioms q11_17_29
#print axioms q11_17_31
#print axioms q11_17_37
#print axioms q11_17_41
#print axioms q11_17_43
#print axioms q11_17_47
end Zelinsky.NineDraft
