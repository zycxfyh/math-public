import N6K3R1Checks0
import N6K3R1Checks1
import N6K3R1Checks2
import N6K3R1Checks3
import N6K3R1Checks4
import N6K3R1Checks5
import N6K3R1Checks6
import N6K3R1Checks7
import N6K3R1Checks8
import N6K3R1Checks9
import N6K3R1Checks10
import N6K3R1Checks11
import N6K3R1Checks12
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K3R1all (q : Fin 99) : checkRange (2 : Key 3) (some 1) N6K3R1rows (q.val*20) 20 = true := by
  fin_cases q
  · exact N6K3R1chk0
  · exact N6K3R1chk1
  · exact N6K3R1chk2
  · exact N6K3R1chk3
  · exact N6K3R1chk4
  · exact N6K3R1chk5
  · exact N6K3R1chk6
  · exact N6K3R1chk7
  · exact N6K3R1chk8
  · exact N6K3R1chk9
  · exact N6K3R1chk10
  · exact N6K3R1chk11
  · exact N6K3R1chk12
  · exact N6K3R1chk13
  · exact N6K3R1chk14
  · exact N6K3R1chk15
  · exact N6K3R1chk16
  · exact N6K3R1chk17
  · exact N6K3R1chk18
  · exact N6K3R1chk19
  · exact N6K3R1chk20
  · exact N6K3R1chk21
  · exact N6K3R1chk22
  · exact N6K3R1chk23
  · exact N6K3R1chk24
  · exact N6K3R1chk25
  · exact N6K3R1chk26
  · exact N6K3R1chk27
  · exact N6K3R1chk28
  · exact N6K3R1chk29
  · exact N6K3R1chk30
  · exact N6K3R1chk31
  · exact N6K3R1chk32
  · exact N6K3R1chk33
  · exact N6K3R1chk34
  · exact N6K3R1chk35
  · exact N6K3R1chk36
  · exact N6K3R1chk37
  · exact N6K3R1chk38
  · exact N6K3R1chk39
  · exact N6K3R1chk40
  · exact N6K3R1chk41
  · exact N6K3R1chk42
  · exact N6K3R1chk43
  · exact N6K3R1chk44
  · exact N6K3R1chk45
  · exact N6K3R1chk46
  · exact N6K3R1chk47
  · exact N6K3R1chk48
  · exact N6K3R1chk49
  · exact N6K3R1chk50
  · exact N6K3R1chk51
  · exact N6K3R1chk52
  · exact N6K3R1chk53
  · exact N6K3R1chk54
  · exact N6K3R1chk55
  · exact N6K3R1chk56
  · exact N6K3R1chk57
  · exact N6K3R1chk58
  · exact N6K3R1chk59
  · exact N6K3R1chk60
  · exact N6K3R1chk61
  · exact N6K3R1chk62
  · exact N6K3R1chk63
  · exact N6K3R1chk64
  · exact N6K3R1chk65
  · exact N6K3R1chk66
  · exact N6K3R1chk67
  · exact N6K3R1chk68
  · exact N6K3R1chk69
  · exact N6K3R1chk70
  · exact N6K3R1chk71
  · exact N6K3R1chk72
  · exact N6K3R1chk73
  · exact N6K3R1chk74
  · exact N6K3R1chk75
  · exact N6K3R1chk76
  · exact N6K3R1chk77
  · exact N6K3R1chk78
  · exact N6K3R1chk79
  · exact N6K3R1chk80
  · exact N6K3R1chk81
  · exact N6K3R1chk82
  · exact N6K3R1chk83
  · exact N6K3R1chk84
  · exact N6K3R1chk85
  · exact N6K3R1chk86
  · exact N6K3R1chk87
  · exact N6K3R1chk88
  · exact N6K3R1chk89
  · exact N6K3R1chk90
  · exact N6K3R1chk91
  · exact N6K3R1chk92
  · exact N6K3R1chk93
  · exact N6K3R1chk94
  · exact N6K3R1chk95
  · exact N6K3R1chk96
  · exact N6K3R1chk97
  · exact N6K3R1chk98
theorem N6K3R1exact : Exact (2 : Key 3) (some 1) 7 := by
  apply exact_certified N6K3R1rows 1980 1960 N6K3R1tree
  · intro i hi
    have hq : i/20<99 := by omega
    have hh : checkRange (2 : Key 3) (some 1) N6K3R1rows (i/20*20) 20 = true := N6K3R1all ⟨i/20,hq⟩
    exact range_sound hh (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount


