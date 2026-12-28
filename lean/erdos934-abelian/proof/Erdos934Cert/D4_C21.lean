import Erdos934Cert.D4_C21_Base
import Erdos934Cert.D4_C21_A1
import Erdos934Cert.D4_C21_Batch1

/- UNCOMPILED group aggregate. Covers ALL leading codes including empty shards. -/
namespace Erdos934.AbelianSix.ProofData.D4_C21
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rejected_all (a : Fin 21) : ∀ b : Fin 21, Norm2 decode key a b → (a,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 a b)) := by
  fin_cases a
  · exact checkedShard2 decode key W 0 [] (by rfl) (by decide)
  · exact rejected_1
  · exact rejected_2
  · exact rejected_3
  · exact rejected_4
  · exact rejected_5
  · exact rejected_6
  · exact rejected_7
  · exact rejected_8
  · exact rejected_9
  · exact checkedShard2 decode key W 10 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 11 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 12 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 13 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 14 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 15 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 16 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 17 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 18 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 19 [] (by rfl) (by decide)
  · exact checkedShard2 decode key W 20 [] (by rfl) (by decide)
theorem normalize_cover (g : Fin 2 → G) (hg : DistinctPairs g)
    (hc : Covers (SignedK g)) : ∃ a b, (a,b) ∈ W ∧ Norm2 decode key a b ∧ SignedK (decode ∘ tuple2 a b) = SignedK g := by
  obtain ⟨a,b,hn,hs⟩ := normalize2 decode key g hg decode_key decode_surj
  refine ⟨a,b,?_,hn,hs⟩
  by_contra h
  exact rejected_all a b hn h (by rw [hs]; exact hc)



-- Known good rejection and two independently specified negative controls.
example : checkRow2 decode 1 ⟨2,0,0,6⟩ = true := by rfl
example : checkRow2 decode 1 ⟨2,0,0,0⟩ = false := by rfl
example : rowKeys2 ([] : List (RejectRow2 21)) ≠ expected2 decode key W 1 := by decide

end Erdos934.AbelianSix.ProofData.D4_C21
