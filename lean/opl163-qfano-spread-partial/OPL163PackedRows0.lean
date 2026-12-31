import OPL163PackedCheck
namespace OPL163
set_option maxHeartbeats 4000000
theorem rowFast1 : RowFast 1 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast2 : RowFast 2 := by
  unfold RowFast labelValid isSpread
  decide

theorem rowFast3 : RowFast 3 := by
  unfold RowFast labelValid isSpread
  decide
end OPL163
