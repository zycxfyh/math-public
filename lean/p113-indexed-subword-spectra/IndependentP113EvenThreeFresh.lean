import P113GlobalThreeEven

namespace P113Ternary
open Letter OriginalBh

example : ¬∃ t : Tm 10, GlobalModSym t (@OriginalBh.m 3) (eO:B 3) 3 4 := by
  rintro ⟨t,ht⟩
  exact original_order3_even (by decide : 3 ≤ 3) (by decide : 8 ≤ 10)
    (by decide : 10 % 2 = 0) t ht

example : ¬∃ t : Tm 12, GlobalModSym t (@OriginalBh.m 4) (eO:B 4) 3 2 := by
  rintro ⟨t,ht⟩
  exact original_order3_even (by decide : 3 ≤ 4) (by decide : 8 ≤ 12)
    (by decide : 12 % 2 = 0) t ht

example : ¬ (([o,o,o,o,x,o,x,x,o,o] : List Letter).sublistsLen 1).Perm
    (trialD8R.sublistsLen 1) := by decide +kernel

#check original_order3_even
#print axioms trialD8_deck
#print axioms trialD70_deck
#print axioms trialD72_deck
#print axioms global_three_comparison
#print axioms no_order3_eight
#print axioms no_order3_ten
#print axioms no_order3_twelve
#print axioms original_order3_even
end P113Ternary
