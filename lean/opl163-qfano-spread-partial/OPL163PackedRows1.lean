import OPL163PackedCheck
namespace OPL163
set_option maxHeartbeats 4000000
theorem rowFast4 : RowFast 4 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast5 : RowFast 5 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast6 : RowFast 6 := by
  unfold RowFast labelValid isSpread
  decide
end OPL163
