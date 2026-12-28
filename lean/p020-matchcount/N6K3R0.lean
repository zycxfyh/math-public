import N6K3R0Checks0
import N6K3R0Checks1
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K3R0all (q : Fin 13) : checkRange (2 : Key 3) (some 0) N6K3R0rows (q.val*20) 20 = true := by
  fin_cases q
  · exact N6K3R0chk0
  · exact N6K3R0chk1
  · exact N6K3R0chk2
  · exact N6K3R0chk3
  · exact N6K3R0chk4
  · exact N6K3R0chk5
  · exact N6K3R0chk6
  · exact N6K3R0chk7
  · exact N6K3R0chk8
  · exact N6K3R0chk9
  · exact N6K3R0chk10
  · exact N6K3R0chk11
  · exact N6K3R0chk12
theorem N6K3R0exact : Exact (2 : Key 3) (some 0) 5 := by
  apply exact_certified N6K3R0rows 260 258 N6K3R0tree
  · intro i hi
    have hq : i/20<13 := by omega
    have hh : checkRange (2 : Key 3) (some 0) N6K3R0rows (i/20*20) 20 = true := N6K3R0all ⟨i/20,hq⟩
    exact range_sound hh (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount


