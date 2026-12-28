import Lean962Data.Summary00
import Lean962Data.Summary01
import Lean962Data.Summary02
import Lean962Data.Summary03
import Lean962Data.Summary04
import Lean962Data.Summary05

namespace Erdos962Finite.Data
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
def full : List (CertifiedChunk 190) := group00 ++ group01 ++ group02 ++ group03 ++ group04 ++ group05 ++ group06 ++ group07 ++ group08 ++ group09 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25 ++ group26 ++ group27 ++ group28
theorem coverage : chainOK 10000000 full 0=true := by
  unfold full
  simp only [List.append_assoc]
  exact (chainOK_join cover00 (chainOK_join cover01 (chainOK_join cover02 (chainOK_join cover03 (chainOK_join cover04 (chainOK_join cover05 (chainOK_join cover06 (chainOK_join cover07 (chainOK_join cover08 (chainOK_join cover09 (chainOK_join cover10 (chainOK_join cover11 (chainOK_join cover12 (chainOK_join cover13 (chainOK_join cover14 (chainOK_join cover15 (chainOK_join cover16 (chainOK_join cover17 (chainOK_join cover18 (chainOK_join cover19 (chainOK_join cover20 (chainOK_join cover21 (chainOK_join cover22 (chainOK_join cover23 (chainOK_join cover24 (chainOK_join cover25 (chainOK_join cover26 (chainOK_join cover27 cover28 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
def short : List (ℕ × ℕ) := heights00 ++ heights01 ++ heights02 ++ heights03 ++ heights04 ++ heights05 ++ heights06 ++ heights07 ++ heights08 ++ heights09 ++ heights10 ++ heights11 ++ heights12 ++ heights13 ++ heights14 ++ heights15 ++ heights16 ++ heights17 ++ heights18 ++ heights19 ++ heights20 ++ heights21 ++ heights22 ++ heights23 ++ heights24 ++ heights25 ++ heights26 ++ heights27 ++ heights28
theorem short_eq : chainHeights full = short := by
  simp only [full, chainHeights_append, proj00, proj01, proj02, proj03, proj04, proj05, proj06, proj07, proj08, proj09, proj10, proj11, proj12, proj13, proj14, proj15, proj16, proj17, proj18, proj19, proj20, proj21, proj22, proj23, proj24, proj25, proj26, proj27, proj28, short]
theorem exact209 : chainStarts 209 full={9176328} := by
  rw [chainStarts_eq_heightStarts, short_eq]
  decide +kernel
theorem exact210 : chainStarts 210 full=∅ := by
  rw [chainStarts_eq_heightStarts, short_eq]
  decide +kernel
theorem exactHistogram : histogram full=[157,114,107,65,61,57,53,13,12,11,10,9,8,7,6,5,4,3,2,1,0] := by
  simp only [histogram, chainStarts_eq_heightStarts, short_eq]
  decide +kernel
theorem finiteGreatest : greatestK 10000000=209 := greatestK_eq_209 coverage exact209 exact210
theorem exactUnique : ∀ m, (m≤10000000 ∧ Good m 209) ↔ m=9176328 := (chain_greatest coverage exact209 exact210).2.2
theorem upper : ∀ k>209, ¬∃ m≤10000000, Good m k := (chain_greatest coverage exact209 exact210).2.1
theorem finiteCountsExact (k : ℕ) (hk : 190≤k) : ∀ m, (m≤10000000 ∧ Good m k) ↔ m∈chainStarts k full := chain_exact_filter coverage hk
-- Positive and non-vacuous negative controls, independent of generated data.
example : scanOK 2 0 [.blocked 1 1 []] 0=true := by decide +kernel
example : scanOK 2 1 [.blocked 1 1 []] 0=false := by decide +kernel
example : smoothOK 2 3 [3]=false := by decide +kernel
example : heightOK 2 4 2 [5,3] 6 [2,3]=true := by decide +kernel
example : heightOK 2 4 2 [5,5] 6 [2,3]=false := by decide +kernel
#print axioms finiteGreatest
#print axioms exactUnique
#print axioms upper
#print axioms finiteCountsExact
#print axioms exactHistogram
end Erdos962Finite.Data
