import P036F3PointwiseOriginal

/- UNCOMPILED independent import target. All arithmetic checks are literal
   kernel decide/norm_num; no native_decide. -/
namespace P036F3PointwiseAudit
open P036F3PointwiseCert P036F3PointwiseSound
open P036F3PointwiseOriginal

#check original_f3_plenary_at_most_twenty
#check original_eps_one
#check all_three_operators
#check pointwise_side
#check kernel_pair_identities
#check actual_sequence_relation
#check rowFor_good
#check rowFor_negative

-- A genuine defect when the affine-offset factor is omitted: L(X)=X
-- annihilates the zero linear part, but the constant sequence still has
-- nonzero result under L(Shift²). This tests the literal recurrence guard.
theorem offset_necessary :
    ev (0:F) [0,1]=0 ∧
    ev (shift F) (evenCoeffs [0,1]) (fun _=> (1:F)) 0≠0:=by
  constructor
  · simp [ev]
  · norm_num [ev,evenCoeffs,shift_apply,sc_end_apply,Module.End.mul_apply]

-- Test actual noncommutative rewrite hypothesis. Dropping anticommutation
-- is false even when S=Z=1 in F3. (0,1)·(X,0) rewrites to (0,-X).
theorem anticommuting_necessary :
    ep (1:F) (1:F) (pairMul 0 ([],[1]) ([0,1],[])) ≠
      ep (1:F) (1:F) ([],[1])*ep (1:F) (1:F) ([0,1],[]):=by
  decide

#print axioms original_f3_plenary_at_most_twenty
#print axioms original_eps_one
#print axioms all_three_operators
#print axioms pointwise_side
#print axioms quotient_annihilator
#print axioms kernel_pair_identities
#print axioms kernel_both
#print axioms ep_mul
#print axioms ev_eqP
#print axioms actual_sequence_relation
#print axioms row_recurrence_shape
#print axioms rowFor_good
#print axioms rowFor_negative
#print axioms offset_necessary
#print axioms anticommuting_necessary
end P036F3PointwiseAudit
