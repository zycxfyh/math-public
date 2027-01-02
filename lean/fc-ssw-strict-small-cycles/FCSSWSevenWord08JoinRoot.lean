/- Exact arc composition for word08 at path r; no reduction of combined tree. -/
import FCSSWSevenWord08Leaf4
import FCSSWSevenWord08Join5
namespace FCSSWSevenCert

def word08StateRoot : State :=
  ⟨#v[#v[none,some 0,none,none,none,none,none],
      #v[none,none,some 0,none,none,none,none],
      #v[none,none,none,some 0,none,none,none],
      #v[none,none,none,none,some 0,none,none],
      #v[none,none,none,none,none,some 1,none],
      #v[none,none,none,none,none,none,some 2],
      #v[some 1,none,none,none,none,none,none]],
   #v[#v[63,30,28,24,16,32,80],
      #v[1,2,4,8,48,32,65],
      #v[1,66,4,8,16,104,64]]⟩

def word08TreeRoot : ProofTree := .arc 0 5 .dead .dead .dead .dead word08Tree4 word08Tree5

theorem word08_edgeRoot_4 : tryArc word08StateRoot 5 0 1=some word08State4 := by decide
theorem word08_edgeRoot_5 : tryArc word08StateRoot 5 0 2=some word08State5 := by decide

theorem word08_blockRoot_checked : checkTree word08StateRoot word08TreeRoot=true := by
  unfold word08TreeRoot
  apply arc_join_check
  · decide
  · exact checked_child_none_intro (by decide)
  · exact checked_child_none_intro (by decide)
  · exact checked_child_none_intro (by decide)
  · exact checked_child_none_intro (by decide)
  · exact checked_child_some_intro word08_edgeRoot_4 word08_block4_checked
  · exact checked_child_some_intro word08_edgeRoot_5 word08_block5_checked

end FCSSWSevenCert
