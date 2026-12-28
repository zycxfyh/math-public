import N6K3UChecks0
import N6K3UChecks1
import N6K3UChecks2
namespace MatchingCount
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem N6K3Uall (q : Fin 23) : checkRange (2 : Key 3) none N6K3Urows (q.val*20) 20 = true := by
  fin_cases q
  · exact N6K3Uchk0
  · exact N6K3Uchk1
  · exact N6K3Uchk2
  · exact N6K3Uchk3
  · exact N6K3Uchk4
  · exact N6K3Uchk5
  · exact N6K3Uchk6
  · exact N6K3Uchk7
  · exact N6K3Uchk8
  · exact N6K3Uchk9
  · exact N6K3Uchk10
  · exact N6K3Uchk11
  · exact N6K3Uchk12
  · exact N6K3Uchk13
  · exact N6K3Uchk14
  · exact N6K3Uchk15
  · exact N6K3Uchk16
  · exact N6K3Uchk17
  · exact N6K3Uchk18
  · exact N6K3Uchk19
  · exact N6K3Uchk20
  · exact N6K3Uchk21
  · exact N6K3Uchk22
theorem N6K3Uexact : Exact (2 : Key 3) none 8 := by
  apply exact_certified N6K3Urows 460 455 N6K3Utree
  · intro i hi
    have hq : i/20<23 := by omega
    have hh : checkRange (2 : Key 3) none N6K3Urows (i/20*20) 20 = true := N6K3Uall ⟨i/20,hq⟩
    exact range_sound hh (by omega) (by omega)
  · decide
  · decide
  · decide
  · decide
  · decide
end MatchingCount


