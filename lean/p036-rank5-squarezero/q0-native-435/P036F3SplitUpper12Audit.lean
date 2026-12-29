import P036F3SplitUpper12Original
/- Independent import: exact original statement and actual certificate mutation. -/
noncomputable section
namespace P036F3SplitUpper12Audit
open Module Q0Native P036F3PointwiseCert P036F3PointwiseSound P036F3SplitUpper12
open P036F3SplitUpper12Cert P036F3Irreducible
variable {V:Type*}[AddCommGroup V][Module F V]
theorem independent_original_selected_split12
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    (h:Conditions m ω e n S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 12:=
  original_selected_split_at_most_twelve m ω e n S h hRow hIdem

def mutatedCert:P036F3EpsilonCert.Cert:=
  {cert1 with coeffs:=[(0,2),(1,2),(2,2),(3,2),(4,1),(5,2)]}
theorem coefficient_mutation_rejected:
  P036F3EpsilonCert.good (rowsFor ds1) mutatedCert=false:=by decide

theorem trivial_operator_rel:Rel (1:Module.End F F) 0:=by
  constructor <;> simp [m0,mp,mm,cp,cm,zz]
theorem identity_shift_is_false:
    (0:Module.End F F)^3*(cp 1 0)^2+1 ≠0:=by simp [cp]

#check @original_selected_split_at_most_twelve
#check @split_five_operators
#check @A3_cp2_zero
#check @A3_cm2_zero
#print axioms P036F3SplitUpper12.original_rel
#print axioms P036F3SplitUpper12.alt_of_rel
#print axioms P036F3SplitUpper12Cert.rowsFor_sound
#print axioms P036F3SplitUpper12Cert.cert1_good
#print axioms P036F3SplitUpper12Cert.cut1
#print axioms P036F3SplitUpper12Cert.target_eval_zero
#print axioms P036F3SplitUpper12.rows_evaluate_zero
#print axioms P036F3SplitUpper12.A3_cp2_zero
#print axioms P036F3SplitUpper12.A3_cm2_zero
#print axioms P036F3SplitUpper12.split_five_operators
#print axioms P036F3SplitUpper12.split_twelve_operator_annihilator
#print axioms P036F3SplitUpper12.original_selected_split_at_most_twelve
#print axioms independent_original_selected_split12
#print axioms coefficient_mutation_rejected
#print axioms trivial_operator_rel
#print axioms identity_shift_is_false
#print axioms P036F3SplitUpper12Cert.cert2_good
#print axioms P036F3SplitUpper12Cert.cut2
#print axioms P036F3SplitUpper12Cert.cert3_good
#print axioms P036F3SplitUpper12Cert.cut3
#print axioms P036F3SplitUpper12Cert.cert4_good
#print axioms P036F3SplitUpper12Cert.cut4
#print axioms P036F3SplitUpper12Cert.cert5_good
#print axioms P036F3SplitUpper12Cert.cut5
#print axioms P036F3SplitUpper12Cert.cert6_good
#print axioms P036F3SplitUpper12Cert.cut6
#print axioms P036F3SplitUpper12Cert.cert7_good
#print axioms P036F3SplitUpper12Cert.cut7
#print axioms P036F3SplitUpper12Cert.cert8_good
#print axioms P036F3SplitUpper12Cert.cut8
#print axioms P036F3SplitUpper12Cert.cert9_good
#print axioms P036F3SplitUpper12Cert.cut9
#print axioms P036F3SplitUpper12Cert.cert10_good
#print axioms P036F3SplitUpper12Cert.cut10
#print axioms P036F3SplitUpper12Cert.cert11_good
#print axioms P036F3SplitUpper12Cert.cut11
#print axioms P036F3SplitUpper12Cert.cert12_good
#print axioms P036F3SplitUpper12Cert.cut12
#print axioms P036F3SplitUpper12Cert.cert13_good
#print axioms P036F3SplitUpper12Cert.cut13
#print axioms P036F3SplitUpper12Cert.cert14_good
#print axioms P036F3SplitUpper12Cert.cut14
#print axioms P036F3SplitUpper12Cert.cert15_good
#print axioms P036F3SplitUpper12Cert.cut15
#print axioms P036F3SplitUpper12Cert.cert16_good
#print axioms P036F3SplitUpper12Cert.cut16
#print axioms P036F3SplitUpper12Cert.cert17_good
#print axioms P036F3SplitUpper12Cert.cut17
#print axioms P036F3SplitUpper12Cert.cert18_good
#print axioms P036F3SplitUpper12Cert.cut18
#print axioms P036F3SplitUpper12Cert.cert19_good
#print axioms P036F3SplitUpper12Cert.cut19
#print axioms P036F3SplitUpper12Cert.cert20_good
#print axioms P036F3SplitUpper12Cert.cut20
#print axioms P036F3SplitUpper12Cert.cert21_good
#print axioms P036F3SplitUpper12Cert.cut21
#print axioms P036F3SplitUpper12Cert.cert22_good
#print axioms P036F3SplitUpper12Cert.cut22
#print axioms P036F3SplitUpper12Cert.cert23_good
#print axioms P036F3SplitUpper12Cert.cut23
#print axioms P036F3SplitUpper12Cert.cert24_good
#print axioms P036F3SplitUpper12Cert.cut24
#print axioms P036F3SplitUpper12Cert.cert25_good
#print axioms P036F3SplitUpper12Cert.cut25
#print axioms P036F3SplitUpper12Cert.cert26_good
#print axioms P036F3SplitUpper12Cert.cut26
#print axioms P036F3SplitUpper12Cert.cert27_good
#print axioms P036F3SplitUpper12Cert.cut27
#print axioms P036F3SplitUpper12Cert.cert28_good
#print axioms P036F3SplitUpper12Cert.cut28
#print axioms P036F3SplitUpper12Cert.cert29_good
#print axioms P036F3SplitUpper12Cert.cut29
#print axioms P036F3SplitUpper12Cert.cert30_good
#print axioms P036F3SplitUpper12Cert.cut30
#print axioms P036F3SplitUpper12Cert.cert31_good
#print axioms P036F3SplitUpper12Cert.cut31
end P036F3SplitUpper12Audit
