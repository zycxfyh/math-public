import OPL163PackedCheck
import OPL163SpreadWitnessData
namespace OPL163
set_option maxHeartbeats 4000000
theorem rowFast32 : RowFast 32 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast33 : RowFast 33 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast34 : RowFast 34 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast35 : RowFast 35 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData35.2, witnessData35.1⟩

theorem rowFast36 : RowFast 36 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData36.2, witnessData36.1⟩

theorem rowFast37 : RowFast 37 := by
  unfold RowFast labelValid isSpread
  decide
end OPL163
