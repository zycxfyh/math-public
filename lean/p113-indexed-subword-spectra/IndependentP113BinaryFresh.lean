import P113BinaryAudit
open P113Binary
#check native_spectrum_three
#check native_power_necessary
#check length_spectrum_one
#check length_spectrum_two
#print axioms occ_native
#print axioms sym_native_iff
#print axioms even_choose_succ
#print axioms sym_append
#print axioms sym_double
#print axioms tm_symmetric
#print axioms power_dvd_len
#print axioms word12_sym
#print axioms unattainable_four
#print axioms length_spectrum_one
#print axioms length_spectrum_two
#print axioms length_spectrum_three
#print axioms native_spectrum_three
#print axioms native_power_necessary
example : Attainable 3 12 := ⟨word12,word12_len,word12_sym⟩
example : ¬Attainable 3 4 := unattainable_four
example : (([false,false,true,true] : List Bool).sublistsLen 1).count [false] = 2 := by decide
