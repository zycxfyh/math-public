import OPL163PackedCheck
import OPL163SpreadWitnessData
namespace OPL163
set_option maxHeartbeats 4000000
theorem rowFast23 : RowFast 23 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast24 : RowFast 24 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast25 : RowFast 25 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast26 : RowFast 26 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast27 : RowFast 27 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast28 : RowFast 28 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast29 : RowFast 29 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast30 : RowFast 30 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast31 : RowFast 31 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData31.2, witnessData31.1⟩
end OPL163
