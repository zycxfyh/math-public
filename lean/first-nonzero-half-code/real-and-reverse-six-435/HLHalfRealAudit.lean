import HLHalfRealForward
import HLHalfRealReverse
import HLHalfReverseAudit

namespace HLHalf.RealAudit
open HLHalf HLHalf.Fiber HLHalf.RealConstants HLHalf.RealForward HLHalf.RealReverse
open HLHalf.ReverseOriginal HLHalf.ReverseAudit

theorem one_fractional_failure :
    ¬ (quotDist [(0,0)] [(1,-1)]:ℝ)≤(3/2:ℝ)*
      (natOutDist (oneCoding.f [(0,0)]) (oneCoding.f [(1,-1)]):ℝ):=by
  change ¬ (quotDist [(0,0)] [(1,-1)]:ℝ)≤(3/2:ℝ)*
    (natOutDist (encodeNat [(0,0)]) (encodeNat [(1,-1)]):ℝ)
  have h:=n1_actual_dist (0,0) (1,-1)
  rw [h.1,h.2,one_reverse_sharp.1,one_reverse_sharp.2]
  norm_num

theorem two_fractional_failure:
    ¬ (quotDist x2 y2:ℝ)≤(7/2:ℝ)*(natOutDist (reverseNat x2) (reverseNat y2):ℝ):=by
  have h:=two_bound_attained_control
  rw [h.2.2.1,h.2.2.2]
  norm_num

#check no_two_sided_real
#check oneCoding_both
#check sharp_forward_real
#check sharp_inverse_real_one
#check sharp_inverse_real_two
#check upper_inverse_real_eight
#print axioms quot_nonneg
#print axioms natout_nonneg
#print axioms no_two_sided_real
#print axioms restrict_reverse_real
#print axioms oneCoding
#print axioms oneCoding_both
#print axioms force_same_codes_real
#print axioms forward_real_ge_two
#print axioms sharp_forward_real
#print axioms inverse_real_ge_four
#print axioms sharp_inverse_real_two
#print axioms inverse_real_ge_two_one
#print axioms sharp_inverse_real_one
#print axioms upper_inverse_real_eight
#print axioms one_fractional_failure
#print axioms two_fractional_failure
end HLHalf.RealAudit
