import OPL163PackedCheck
namespace OPL163
set_option maxHeartbeats 4000000 in
theorem rowFast0 : RowFast 0 := by
  unfold RowFast labelValid isSpread
  decide
end OPL163
