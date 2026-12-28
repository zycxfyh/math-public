import N6K2R1Checks0
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K2R1all (q : Fin 1) : checkRange (1 : Key 3) (some 1) N6K2R1rows (q.val*20) 20 = true := by
  fin_cases q
  · exact N6K2R1chk0
theorem N6K2R1exact : Exact (1 : Key 3) (some 1) 3 := by
  apply exact_certified N6K2R1rows 20 12 N6K2R1tree
  · intro i hi
    have hq : i/20<1 := by omega
    have hh : checkRange (1 : Key 3) (some 1) N6K2R1rows (i/20*20) 20 = true := N6K2R1all ⟨i/20,hq⟩
    exact range_sound hh (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount


