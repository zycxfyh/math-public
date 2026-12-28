import N6K2UChecks0
import N6K2UChecks1
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K2Uall (q : Fin 15) : checkRange (1 : Key 3) none N6K2Urows (q.val*20) 20 = true := by
  fin_cases q
  · exact N6K2Uchk0
  · exact N6K2Uchk1
  · exact N6K2Uchk2
  · exact N6K2Uchk3
  · exact N6K2Uchk4
  · exact N6K2Uchk5
  · exact N6K2Uchk6
  · exact N6K2Uchk7
  · exact N6K2Uchk8
  · exact N6K2Uchk9
  · exact N6K2Uchk10
  · exact N6K2Uchk11
  · exact N6K2Uchk12
  · exact N6K2Uchk13
  · exact N6K2Uchk14
theorem N6K2Uexact : Exact (1 : Key 3) none 7 := by
  apply exact_certified N6K2Urows 300 294 N6K2Utree
  · intro i hi
    have hq : i/20<15 := by omega
    have hh : checkRange (1 : Key 3) none N6K2Urows (i/20*20) 20 = true := N6K2Uall ⟨i/20,hq⟩
    exact range_sound hh (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount


