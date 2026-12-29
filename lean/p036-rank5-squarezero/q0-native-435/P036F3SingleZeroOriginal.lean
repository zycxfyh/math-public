import P036F3SingleZeroTransfer
import P036F3ChosenAnnihilator
/- UNCOMPILED single new row: P=X(X+1). -/
noncomputable section
namespace P036F3Irreducible
open Q0Native P036F3PointwiseCert P036F3PointwiseSound
variable {V:Type*}[AddCommGroup V][Module F V]

theorem original_single_zero_plus_twelve
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    (h:Conditions m ω e n S)
    (hRow:ChosenPrincipalCubic m ω ((1:F)-1) ((0:F)-1) (-(0:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):
    PlenaryAt m ω 12:=
  original_chosen_annihilator m ω e n S h 0 1 hRow hIdem single_zeroL 12
    (by decide) (by decide) (by decide) single_zero_row_annihilation

#print axioms original_single_zero_plus_twelve
end P036F3Irreducible
