import LovaszDenseWordSemantics
import LovaszDenseCycleTypes

namespace LovaszDenseWitness

/-- Synthetic exact word-control fixture with six disjoint selected
edges covering 0..11. This is not one of the 21824 normalized cases. -/
def Econtrol (i:EdgeId):Edge :=
  if h:i.val<6 then ⟨⟨2*i.val,by omega⟩,⟨2*i.val+1,by omega⟩,if i=0 then 1 else 0⟩
  else ⟨0,12,0⟩

def rootControl (r:Colour):Vertex := if r=0 then 12 else ⟨r.val,by omega⟩
def alternateWord : Nat := 63+31*2^20
def missingWord : Nat := 63+6*2^20+2^25
example : check Econtrol rootControl alternateWord=true := by decide +kernel
example : check Econtrol rootControl missingWord=true := by decide +kernel
example : check Econtrol rootControl (alternateWord-1)=false := by decide +kernel
example : check Econtrol rootControl (missingWord-1)=false := by decide +kernel
/-- The guard cannot accept a missing-edge reason where that edge
is actually selected. -/
example : check Econtrol rootControl (63+2^20+2^25)=false := by decide +kernel

#print axioms LovaszDenseCycleTypes.only_three_types
#print axioms check_sound
#print axioms matching_of_word
#print axioms word_refutes
end LovaszDenseWitness
