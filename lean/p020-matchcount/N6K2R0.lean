import N6K2R0Checks0
import N6K2R0Checks1
import N6K2R0Checks2
import N6K2R0Checks3
import N6K2R0Checks4
import N6K2R0Checks5
import N6K2R0Checks6
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K2R0all (q : Fin 54) : checkRange (1 : Key 3) (some 0) N6K2R0rows (q.val*20) 20 = true := by
  fin_cases q
  · exact N6K2R0chk0
  · exact N6K2R0chk1
  · exact N6K2R0chk2
  · exact N6K2R0chk3
  · exact N6K2R0chk4
  · exact N6K2R0chk5
  · exact N6K2R0chk6
  · exact N6K2R0chk7
  · exact N6K2R0chk8
  · exact N6K2R0chk9
  · exact N6K2R0chk10
  · exact N6K2R0chk11
  · exact N6K2R0chk12
  · exact N6K2R0chk13
  · exact N6K2R0chk14
  · exact N6K2R0chk15
  · exact N6K2R0chk16
  · exact N6K2R0chk17
  · exact N6K2R0chk18
  · exact N6K2R0chk19
  · exact N6K2R0chk20
  · exact N6K2R0chk21
  · exact N6K2R0chk22
  · exact N6K2R0chk23
  · exact N6K2R0chk24
  · exact N6K2R0chk25
  · exact N6K2R0chk26
  · exact N6K2R0chk27
  · exact N6K2R0chk28
  · exact N6K2R0chk29
  · exact N6K2R0chk30
  · exact N6K2R0chk31
  · exact N6K2R0chk32
  · exact N6K2R0chk33
  · exact N6K2R0chk34
  · exact N6K2R0chk35
  · exact N6K2R0chk36
  · exact N6K2R0chk37
  · exact N6K2R0chk38
  · exact N6K2R0chk39
  · exact N6K2R0chk40
  · exact N6K2R0chk41
  · exact N6K2R0chk42
  · exact N6K2R0chk43
  · exact N6K2R0chk44
  · exact N6K2R0chk45
  · exact N6K2R0chk46
  · exact N6K2R0chk47
  · exact N6K2R0chk48
  · exact N6K2R0chk49
  · exact N6K2R0chk50
  · exact N6K2R0chk51
  · exact N6K2R0chk52
  · exact N6K2R0chk53
theorem N6K2R0exact : Exact (1 : Key 3) (some 0) 6 := by
  apply exact_certified N6K2R0rows 1080 1062 N6K2R0tree
  · intro i hi
    have hq : i/20<54 := by omega
    have hh : checkRange (1 : Key 3) (some 0) N6K2R0rows (i/20*20) 20 = true := N6K2R0all ⟨i/20,hq⟩
    exact range_sound hh (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount


