import IARSchurEditTerminal

namespace SchurEdit

#check ese545_edit_lower47
#print axioms ese545_edit_lower47
#check ese545_edit_lower47_relabel
#print axioms ese545_edit_lower47_relabel
#print axioms disjoint_hits
#print axioms block_hits
#print axioms pack_sound
#print axioms color_case_bound
#print axioms seed_size

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem primary_count_control :
    [primary0.length, primary1.length, primary2.length,
     primary3.length, primary4.length, primary5.length] = [52,40,31,41,33,73] := by
  decide +kernel

theorem choice_count_control :
    [terminalRows0.length,terminalRows1.length,terminalRows2.length,
     terminalRows3.length,terminalRows4.length,terminalRows5.length] = [1,10,100,10,100,1] := by
  decide +kernel

theorem known_primary_block : BlockGood 545 eseOld [(546,2)]
    ⟨16,530,2,[16,530]⟩ := by decide +kernel

theorem arithmetic_mutation_rejected : ¬ BlockGood 545 eseOld [(546,2)]
    ⟨16,529,2,[16,529]⟩ := by decide +kernel

theorem duplicate_primary_rejected : ¬ PackGood 545 eseOld [(546,2)]
    (primary2 ++ [⟨16,530,2,[16,530]⟩]) 31 := by decide +kernel

#print axioms primary_count_control
#print axioms choice_count_control
#print axioms known_primary_block
#print axioms arithmetic_mutation_rejected
#print axioms duplicate_primary_rejected

end SchurEdit
