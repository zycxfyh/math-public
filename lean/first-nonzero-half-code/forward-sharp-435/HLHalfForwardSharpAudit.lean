import HLHalfForwardSharp

/- UNCOMPILED fresh-import candidate. Explicit boundary and last-state
   mutation controls are distinct from the universal native theorems. -/
namespace HLHalf.ForwardSharpAudit
open HLHalf HLHalf.Fiber HLHalf.ForwardState HLHalf.ForwardCode
open HLHalf.ForwardOriginal HLHalf.ForwardSharp

def x : List (Int×Int) := [(1,-1),(0,0),(-1,1)]
def y : List (Int×Int) := [(1,-1),(1,0),(-1,1)]

theorem last_state_control :
    stableNat x=[(0,0),(0,0),(0,1)] ∧
    stableNat y=[(0,0),(1,1),(0,1)] ∧
    quotDist x y=1 ∧ natOutDist (stableNat x) (stableNat y)=2 := by decide

def firstShift : List Col → List Coded
  | [] => []
  | (s,d)::xs =>
      let q:=qHead d xs
      (s,headCode d q (firstSign xs))::tailEnc q xs
def firstShiftNat (xs:List (Int×Int)):List (Int×Nat):=
  codeNat (firstShift (rowsToCols xs))

theorem first_state_mutation_fails :
    quotDist x y=1 ∧ natOutDist (firstShiftNat x) (firstShiftNat y)=3 := by decide

theorem zero_head_boundary :
    stableNat [(0,0),(3,-3)]=[(0,0),(0,6)] ∧
    stableNat [(1,0),(3,-3)]=[(1,0),(0,6)] := by decide

theorem last_sign_flip_boundary :
    stableNat [(0,0),(1,-1),(0,0)]=[(0,0),(0,2),(0,0)] ∧
    stableNat [(0,0),(1,-1),(0,1)]=[(0,0),(0,1),(1,0)] := by decide

#check stableCoding
#check stableCoding_forward
#check sharp_forward_constant
#check stable_no_reverse
#print axioms step_budget
#print axioms tail_budget
#print axioms head_budget
#print axioms encode_flip_stable
#print axioms encode_stable_valid
#print axioms decode_stable_valid
#print axioms encode_decode_stable
#print axioms decode_encode_stable
#print axioms encode_stable_eq_iff
#print axioms encode_stable_distance
#print axioms stableNat_sums
#print axioms stableNat_right
#print axioms stableNat_orbit
#print axioms stableNat_onto
#print axioms stableCoding
#print axioms stableCoding_forward
#print axioms forward_constant_ge_two
#print axioms sharp_forward_constant
#print axioms stable_no_reverse
#print axioms last_state_control
#print axioms first_state_mutation_fails
#print axioms zero_head_boundary
#print axioms last_sign_flip_boundary
end HLHalf.ForwardSharpAudit
