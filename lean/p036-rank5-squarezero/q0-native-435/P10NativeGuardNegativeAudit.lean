import P10NativeGuardOriginal
import P10NativeNonmonogenicControl
/-! UNCOMPILED independent semantic negative control. The explicit
weight-one idempotent and principal rank-five example does not generate;
therefore deliberately removing monogenicity would make the two guards
false. No assertion that the P10 theorem fails. -/
namespace P10NativeGuardNegativeAudit
open Q0Native Q0NativeWitness P10NativeNonmonogenicControl
theorem not_original_conditions:¬Conditions bad weight E n0 S:=by
  intro h
  exact bad_not_generated h.gen
theorem actual_bad_word3_nonzero:bad n0 (bad n0 (bad n0 v))≠0:=by
  rw [bad_word3]
  intro hz
  have hh:=congrArg (fun x:V=>x.2.2 3) hz
  norm_num [z] at hh
theorem actual_bad_seed2_nonzero:bad n0 (bad n0 (bad n0 n0))≠0:=by
  rw [bad_seed2]
  intro hz
  have hh:=congrArg (fun x:V=>x.2.2 3) hz
  norm_num [z,Pi.smul_apply,smul_eq_mul] at hh
#print axioms not_original_conditions
#print axioms actual_bad_word3_nonzero
#print axioms actual_bad_seed2_nonzero
#print axioms bad_except_gen
end P10NativeGuardNegativeAudit
