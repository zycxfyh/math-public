module
public import RunGameZ.Normal65SmallNW.Witness

@[expose] public section
namespace RunGameZ.Normal65Small

theorem fin18_draw : ¬ NormalWin 6 5 ([] : List (Fin 18)) ∧ ¬ NormalLoss 6 5 ([] : List (Fin 18)) := by
  exact verifiedDraw n65NWC_0_1 List.nodup_nil
    (show n65NWS_0_1.get? 0 = some (false, [((0,0),18)]) from rfl)
    (rootMatches (by decide) (by decide))
    (show checkFin3Reply 6 5 n65NWS_0_1 (false,[((0,0),18)]) 258637563917 = true from rfl)

theorem fin18_not_win : ¬ NormalWin 6 5 ([] : List (Fin 18)) := fin18_draw.1
theorem fin18_not_loss : ¬ NormalLoss 6 5 ([] : List (Fin 18)) := fin18_draw.2

#print axioms fin18_draw
#print axioms fin18_not_win
#print axioms fin18_not_loss

end RunGameZ.Normal65Small
