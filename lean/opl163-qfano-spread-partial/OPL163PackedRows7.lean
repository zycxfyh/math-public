import OPL163PackedCheck
import OPL163SpreadWitnessData
namespace OPL163
set_option maxHeartbeats 4000000
theorem rowFast38 : RowFast 38 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast39 : RowFast 39 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData39.2, witnessData39.1⟩

theorem rowFast40 : RowFast 40 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast41 : RowFast 41 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData41.2, witnessData41.1⟩

theorem rowFast42 : RowFast 42 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast43 : RowFast 43 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData43.2, witnessData43.1⟩

theorem rowFast44 : RowFast 44 := by
  unfold RowFast labelValid isSpread
  decide
end OPL163
