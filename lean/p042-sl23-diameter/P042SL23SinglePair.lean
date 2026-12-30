import P042SL23Index
namespace SL23Research
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
theorem extremal_idx_full : ballIdx (pairIdx 2 5) 4=Finset.univ := by decide +kernel
theorem extremal_idx_missing : (15:Fin 24) ∉ ballIdx (pairIdx 2 5) 3 := by decide +kernel
end SL23Research
