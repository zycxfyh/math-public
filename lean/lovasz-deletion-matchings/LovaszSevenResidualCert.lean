import LovaszSevenCheckR0
import LovaszSevenCheckR1
import LovaszSevenCheckR2
import LovaszSevenRowsG0
import LovaszSevenRowsG1
import LovaszSevenRowsG2
import LovaszSevenRowsG3
import LovaszSevenRowsG4
import LovaszSevenRowsG5
import LovaszSevenRowsG6
import LovaszSevenRowsG7
import LovaszSevenRowsG8
import LovaszSevenRowsG9
import LovaszSevenRowsG10
import LovaszSevenRowsG11
namespace LovaszMin.SevenResidual
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem all_rows_checked : ∀ r : Fin 64, checkR data r=true := by
  intro r
  fin_cases r
  · exact checkR0
  · exact checkR1
  · exact checkR2
  · exact checkR3
  · exact checkR4
  · exact checkR5
  · exact checkR6
  · exact checkR7
  · exact checkR8
  · exact checkR9
  · exact checkR10
  · exact checkR11
  · exact checkR12
  · exact checkR13
  · exact checkR14
  · exact checkR15
  · exact checkR16
  · exact checkR17
  · exact checkR18
  · exact checkR19
  · exact checkR20
  · exact checkR21
  · exact checkR22
  · exact checkR23
  · exact checkR24
  · exact checkR25
  · exact checkR26
  · exact checkR27
  · exact checkR28
  · exact checkR29
  · exact checkR30
  · exact checkR31
  · exact checkR32
  · exact checkR33
  · exact checkR34
  · exact checkR35
  · exact checkR36
  · exact checkR37
  · exact checkR38
  · exact checkR39
  · exact checkR40
  · exact checkR41
  · exact checkR42
  · exact checkR43
  · exact checkR44
  · exact checkR45
  · exact checkR46
  · exact checkR47
  · exact checkR48
  · exact checkR49
  · exact checkR50
  · exact checkR51
  · exact checkR52
  · exact checkR53
  · exact checkR54
  · exact checkR55
  · exact checkR56
  · exact checkR57
  · exact checkR58
  · exact checkR59
  · exact checkR60
  · exact checkR61
  · exact checkR62
  · exact checkR63
theorem no_fixed_high_residual (g : Graph 7)
    (ha : AdmissibleT g marks) (hm : MinimalT g marks)
    (hr : ∀ i,degree g (root i)=2)
    (hh : ∀ j,3≤degree g (other j) ∧ degree g (other j)≤4) : False :=
  no_residual_fixed data all_rows_checked g ha hm hr hh
#print axioms all_rows_checked
#print axioms no_fixed_high_residual
end LovaszMin.SevenResidual

