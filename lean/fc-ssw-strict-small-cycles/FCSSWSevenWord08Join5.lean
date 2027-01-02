/- Exact arc composition for word08 at path r_5; no reduction of combined tree. -/
import FCSSWSevenWord08Leaf54
import FCSSWSevenWord08Leaf55
namespace FCSSWSevenCert

def word08State5 : State :=
  ⟨#v[#v[none,some 0,none,none,none,none,none],
      #v[none,none,some 0,none,none,none,none],
      #v[none,none,none,some 0,none,none,none],
      #v[none,none,none,none,some 0,none,none],
      #v[none,none,none,none,none,some 1,none],
      #v[some 2,none,none,none,none,none,some 2],
      #v[some 1,none,none,none,none,none,none]],
   #v[#v[63,30,28,24,16,32,80],
      #v[1,2,4,8,48,32,65],
      #v[1,66,4,8,16,105,64]]⟩

def word08Tree5 : ProofTree := .arc 0 4 .dead .dead .dead .dead word08Tree54 word08Tree55

theorem word08_edge5_4 : tryArc word08State5 4 0 1=some word08State54 := by decide
theorem word08_edge5_5 : tryArc word08State5 4 0 2=some word08State55 := by decide

theorem word08_block5_checked : checkTree word08State5 word08Tree5=true := by
  unfold word08Tree5
  apply arc_join_check
  · decide
  · exact checked_child_none_intro (by decide)
  · exact checked_child_none_intro (by decide)
  · exact checked_child_none_intro (by decide)
  · exact checked_child_none_intro (by decide)
  · exact checked_child_some_intro word08_edge5_4 word08_block54_checked
  · exact checked_child_some_intro word08_edge5_5 word08_block55_checked

end FCSSWSevenCert
