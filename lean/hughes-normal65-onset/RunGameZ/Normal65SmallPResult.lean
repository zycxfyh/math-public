module
public import RunGameZ.Normal65SmallP.Witness

@[expose] public section
namespace RunGameZ.Normal65Small

theorem fin19_rank5_loses_for_next : NormalLoss 6 5 [(⟨4, by decide⟩ : Fin 19)] := by
  exact verifiedLoss n65PC_0_1 (by simp)
    (show n65PS_0_1.get? 0 =
      some (stepFin3 6 5 (false, [((0,0),19)]) (0,0) 4 (19-5)) from rfl)
    (rank5Matches (by decide) (by decide))

theorem fin20_rank5_loses_for_next : NormalLoss 6 5 [(⟨4, by decide⟩ : Fin 20)] := by
  exact verifiedLoss n65PC_0_1 (by simp)
    (show n65PS_0_1.get? 3817 =
      some (stepFin3 6 5 (false, [((0,0),20)]) (0,0) 4 (20-5)) from rfl)
    (rank5Matches (by decide) (by decide))

theorem fin19_win : NormalWin 6 5 ([] : List (Fin 19)) := by
  exact verifiedWin n65PC_0_1 List.nodup_nil (rootMatches (by decide) (by decide))
    (show checkFin3Reply 6 5 n65PS_0_1 (false,[((0,0),19)]) 2062 = true from rfl)

theorem fin20_win : NormalWin 6 5 ([] : List (Fin 20)) := by
  exact verifiedWin n65PC_0_1 List.nodup_nil (rootMatches (by decide) (by decide))
    (show checkFin3Reply 6 5 n65PS_0_1 (false,[((0,0),20)]) 256154535951 = true from rfl)

#print axioms fin19_rank5_loses_for_next
#print axioms fin20_rank5_loses_for_next
#print axioms fin19_win
#print axioms fin20_win

end RunGameZ.Normal65Small
