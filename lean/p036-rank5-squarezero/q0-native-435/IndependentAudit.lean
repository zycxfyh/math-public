import Q0NativeWitnessRecurrence
#check Q0Native.q0_upper
#check Q0NativeWitness.conditions
#check Q0NativeWitness.rank_exact
#check Q0NativeWitnessRecurrence.exact_plenary_rank
#check Q0NativeWitnessRecurrence.witness_upper_from_general
#print axioms Q0Native.cubic_differences
#print axioms Q0Native.q0_upper
#print axioms Q0Native.plenary_succ
#print axioms Q0NativeWitness.generated
#print axioms Q0NativeWitness.principal_five
#print axioms Q0NativeWitness.conditions
#print axioms Q0NativeWitness.p_idempotent
#print axioms Q0NativeWitness.zero_quotient
#print axioms Q0NativeWitness.rank_exact
#print axioms Q0NativeWitnessRecurrence.after_four
#print axioms Q0NativeWitnessRecurrence.no_plenary_four
#print axioms Q0NativeWitnessRecurrence.exact_plenary_rank
#print axioms Q0NativeWitnessRecurrence.witness_upper_from_general
open Q0Native Q0NativeWitness Q0NativeWitnessRecurrence
example : Conditions m weight E n0 S := conditions
example : ¬ TrainAt m weight 3 := no_train_four
example : ¬ PlenaryAt m weight 4 := no_plenary_four
example : PlenaryAt m weight 5 := witness_upper_from_general
