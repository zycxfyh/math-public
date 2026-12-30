import HLHalfReverseSixWitness
import HLHalfRealReverse

namespace HLHalf.ReverseSixAudit
open HLHalf HLHalf.Fiber HLHalf.ReverseWalk HLHalf.ReverseCode HLHalf.ReverseMetric
open HLHalf.ReverseOriginal HLHalf.ReverseAudit HLHalf.ReverseUnit HLHalf.ReverseUnitPath
open HLHalf.ReverseSix HLHalf.ReverseSixWitness HLHalf.RealConstants

theorem reverseCoding_six_real (n:Nat):ReverseReal (reverseCoding n) 6:=by
  intro xs ys hx hy
  exact_mod_cast reverseCoding_six n xs ys hx hy

theorem constructed_real_sharp_from_three (n:Nat)(hn:3≤n):
    IsLeast {D:ℝ | ReverseReal (reverseCoding n) D} 6:=by
  refine ⟨reverseCoding_six_real n,?_⟩
  intro D h
  obtain ⟨m,rfl⟩:∃ m:Nat,n=3+m:=⟨n-3,by omega⟩
  have h1:(padded m x3).length=3+m:=by simp [padded,x3] <;> omega
  have h2:(padded m y3).length=3+m:=by simp [padded,y3] <;> omega
  have hh:=h _ _ h1 h2
  change (quotDist (padded m x3) (padded m y3):ℝ)≤
    D*(natOutDist (reverseNat (padded m x3)) (reverseNat (padded m y3)):ℝ) at hh
  rw [input_pad_dist,encode_paddedX,encode_paddedY,output_pad_dist] at hh
  simpa using hh

#check reverseCoding_six
#check constructed_three_sharp
#check constructed_sharp_from_three
#check reverseCoding_six_real
#check constructed_real_sharp_from_three
#print axioms code_up_strict_first
#print axioms code_up_extra
#print axioms code_up_head_budget
#print axioms sum_up_decode
#print axioms code_up_decode
#print axioms row_triangle
#print axioms step_towards
#print axioms decode_reverse_distance_six
#print axioms decodedNat_six
#print axioms reverseCoding_six
#print axioms constructed_three_sharp
#print axioms decode_outX
#print axioms decode_outY
#print axioms encode_paddedX
#print axioms encode_paddedY
#print axioms output_pad_dist
#print axioms input_pad_dist
#print axioms constructed_sharp_from_three
#print axioms reverseCoding_six_real
#print axioms constructed_real_sharp_from_three
end HLHalf.ReverseSixAudit
