import Aggregate962
import PlateauRows0
import PlateauRows1
import PlateauRows2
import PlateauRows3
import PlateauRows4
import PlateauRows5

namespace Erdos962Finite.Extension
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

def pieces209 : List (CertifiedChunk 209) := [block0,block1,block2,block3,block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25,block26,block27,block28,block29,block30,block31,block32,block33,block34,block35,block36,block37]
theorem coverage : chainOK 11687025 pieces209 10000001 = true := by decide +kernel
theorem projection :
    chainHeights pieces209 = [(11466126,209),(11687025,238)] := by decide +kernel

theorem afterTenMillion {m t : ℕ} (lo : 10000001 ≤ m) (hi : m ≤ 11687025) (ht : 209 ≤ t) :
    Good m t ↔ (m = 11466126 ∧ t ≤ 209) ∨ (m = 11687025 ∧ t ≤ 238) := by
  rw [chain_spec coverage ht m lo hi, chainStarts_eq_heightStarts, projection]
  by_cases h : t ≤ 209
  · have h' : t ≤ 238 := by omega
    simp [heightStarts, h, h']
  · by_cases h' : t ≤ 238 <;> simp [heightStarts, h, h']

#print axioms coverage
#print axioms projection
#print axioms afterTenMillion

end Erdos962Finite.Extension
