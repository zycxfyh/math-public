import HLHalfReverseTwo

/- UNCOMPILED audit for constructive reverse-only results, distinct from the
   earlier forward optimum and two-sided obstruction. -/
namespace HLHalf.ReverseAudit
open HLHalf HLHalf.ReverseWalk HLHalf.ReverseCode HLHalf.ReverseMetric
open HLHalf.ReverseOriginal HLHalf.ReverseTwo

def x2 : List (Int×Int) := [(0,0),(0,0)]
def y2 : List (Int×Int) := [(1,-1),(-1,1)]
def x3 : List (Int×Int) := [(1,-1),(-3,3),(1,-1)]
def y3 : List (Int×Int) := [(2,-2),(-2,2),(0,0)]

theorem two_bound_attained_control :
    reverseNat x2=[(0,0),(0,0)] ∧ reverseNat y2=[(0,1),(0,0)] ∧
    natOutDist (reverseNat x2) (reverseNat y2)=1 ∧ quotDist x2 y2=4 := by decide

theorem three_bound_four_fails_for_this_map :
    reverseNat x3=[(0,3),(0,0),(0,1)] ∧ reverseNat y3=[(0,3),(0,1),(0,1)] ∧
    natOutDist (reverseNat x3) (reverseNat y3)=1 ∧ quotDist x3 y3=6 := by decide

def mutantDecode : List Coded → List Col
  | [] => []
  | (s,e)::ys => (s,2*level e ys+parity s)::delta e ys
def mutantDecodeNat (ys:List (Int×Nat)):List (Int×Int) :=
  colsToRows (mutantDecode (natCode ys))
def outA : List (Int×Nat) := [(0,0),(0,1)]
def outB : List (Int×Nat) := [(0,1),(0,0)]

theorem omitted_boundary_collision :
    outA≠outB ∧ rowOrbit (mutantDecodeNat outA) (mutantDecodeNat outB) := by
  unfold rowOrbit
  decide

theorem actual_boundary_separates :
    reverseDecodeNat outA=[(0,0),(1,-1)] ∧
    reverseDecodeNat outB=[(1,-1),(-1,1)] ∧
    ¬rowOrbit (reverseDecodeNat outA) (reverseDecodeNat outB) := by
  unfold rowOrbit
  decide

theorem odd_parity_control :
    reverseDecodeNat [(1,0),(1,0)]=[(1,0),(1,0)] ∧
    reverseNat [(1,0),(1,0)]=[(1,0),(1,0)] := by decide

#check reverseCoding
#check reverseCoding_reverse
#check reverseCoding_two
#check reverseCoding_no_forward
#print axioms walk_delta
#print axioms delta_walk
#print axioms level_anchor
#print axioms anchor_delta
#print axioms encode_decode_reverse
#print axioms decode_encode_reverse
#print axioms encode_reverse_eq_iff
#print axioms delta_dist
#print axioms decode_reverse_distance
#print axioms cols_rows_dist_le
#print axioms reverseNat_sums
#print axioms reverseNat_right
#print axioms reverseNat_orbit
#print axioms reverseNat_onto
#print axioms reverseCoding
#print axioms reverseCoding_reverse
#print axioms head_two_formula
#print axioms decode_two_dist
#print axioms reverseCoding_two
#print axioms reverseCoding_no_forward
#print axioms two_bound_attained_control
#print axioms three_bound_four_fails_for_this_map
#print axioms omitted_boundary_collision
#print axioms actual_boundary_separates
#print axioms odd_parity_control
end HLHalf.ReverseAudit
