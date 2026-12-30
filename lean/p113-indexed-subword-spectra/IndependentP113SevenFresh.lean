import P113GlobalThreeSeven

namespace P113Ternary
open OriginalBh

example : GlobalModSym middleProjectionSeven (@OriginalBh.m 3) (eO:B 3) 3 36 :=
  original_order3_middle_seven (by decide)

example : GlobalModSym middleProjectionSeven (@OriginalBh.m 0) (eO:B 0) 3 37 :=
  original_order3_middle_seven (by decide)

example : ¬GlobalModSym (.var 0 : Tm 7) (@OriginalBh.m 3) (eO:B 3) 3 36 := by
  have hn : (eO:B 3)≠eX := by
    intro he
    have hh:=congrArg Prod.fst he
    change (0:ZMod 8)=1 at hh
    exact (by decide : (0:ZMod 8)≠1) hh
  exact first_projection_not_global_seven _ eO eO eX hn 36

example : sevenTradeL≠sevenTradeR := seven_trade_distinct
example : (sevenTradeL.sublistsLen 3).Perm (sevenTradeR.sublistsLen 3) :=
  seven_trade_perm 3 (by decide)

#check original_order3_middle_seven
#check first_projection_not_global_seven
#print axioms sevenGuess_false
#print axioms sevenGuess_true
#print axioms sevenGuess_correct
#print axioms sevenSignature_of_perm
#print axioms seven_of_length
#print axioms seven_count_bound
#print axioms seven_perm_of_mod
#print axioms seven_middle_of_mod
#print axioms middle_projection_global_seven
#print axioms original_order3_middle_seven
#print axioms seven_trade_perm
#print axioms seven_trade_distinct
#print axioms first_projection_not_global_seven
end P113Ternary
