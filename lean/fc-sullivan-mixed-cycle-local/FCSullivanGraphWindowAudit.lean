import FCSullivanGraphWindow
namespace FCSullivanGraph
theorem backward_wrap_control :
    (6 : Fin 7) ∈ backWindow (by decide : 4 ≤ 7) 0 := by decide +kernel
theorem no_backward_far_control :
    (1 : Fin 7) ∉ backWindow (by decide : 4 ≤ 7) 0 := by decide +kernel
theorem forward_wrap_control :
    (0 : Fin 7) ∈ forwardWindow 6 := by decide +kernel
theorem no_forward_far_control :
    (5 : Fin 7) ∉ forwardWindow 6 := by decide +kernel
#print axioms forward_distance_retreat
#print axioms forward_distance_advance
#print axioms back_window_card
#print axioms forward_window_card
#print axioms back_window_distance
#print axioms forward_window_distance
#print axioms actual_no_mixed_to_sending
#print axioms actual_no_receiving_to_mixed
#print axioms backward_wrap_control
#print axioms no_backward_far_control
#print axioms forward_wrap_control
#print axioms no_forward_far_control
end FCSullivanGraph
