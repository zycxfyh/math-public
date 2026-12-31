import OPL163PackedCheck
import OPL163SpreadWitnessData
namespace OPL163
set_option maxHeartbeats 4000000
theorem rowFast45 : RowFast 45 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast46 : RowFast 46 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData46.2, witnessData46.1⟩

theorem rowFast47 : RowFast 47 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast48 : RowFast 48 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData48.2, witnessData48.1⟩

theorem rowFast49 : RowFast 49 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast50 : RowFast 50 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData50.2, witnessData50.1⟩

theorem rowFast51 : RowFast 51 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast52 : RowFast 52 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast53 : RowFast 53 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast54 : RowFast 54 := by
  unfold RowFast
  exact ⟨by decide, by decide, witnessData54.2, witnessData54.1⟩

theorem rowFast55 : RowFast 55 := by
  unfold RowFast labelValid isSpread
  decide
end OPL163
