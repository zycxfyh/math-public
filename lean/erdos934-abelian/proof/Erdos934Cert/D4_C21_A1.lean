/- UNCOMPILED. 7 exact stored missing-shift witnesses. -/
import Erdos934Cert.D4_C21_Base
namespace Erdos934.AbelianSix.ProofData.D4_C21
def rows_1 : List (RejectRow2 21) := [⟨2,0,0,6⟩,⟨3,0,0,8⟩,⟨4,0,0,10⟩,⟨5,0,0,8⟩,⟨7,0,0,4⟩,⟨9,0,0,5⟩,⟨10,0,0,4⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_1 : rows_1.all (checkRow2 decode 1) = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem keys_1 : rowKeys2 rows_1 = expected2 decode key W 1 := by decide
theorem rejected_1 : ∀ b : Fin 21, Norm2 decode key 1 b → (1,b) ∉ W → ¬ Covers (SignedK (decode ∘ tuple2 1 b)) :=
  checkedShard2 decode key W 1 rows_1 all_1 keys_1
end Erdos934.AbelianSix.ProofData.D4_C21
