import HLHalfReverseUnitPath
import HLHalfReverseAudit

/- UNCOMPILED actual original reverseCoding, sharper dimension-independent
   inverse bound, and exact factor six for this map at n=3. -/
namespace HLHalf.ReverseSix
open HLHalf HLHalf.Fiber HLHalf.ReverseWalk HLHalf.ReverseCode HLHalf.ReverseMetric
open HLHalf.ReverseOriginal HLHalf.ReverseUnitPath HLHalf.ReverseAudit

theorem decodedNat_six (xs ys:List (Int×Nat))(hl:xs.length=ys.length):
    rowDist (reverseDecodeNat xs) (reverseDecodeNat ys)≤6*natOutDist xs ys:=by
  have h1:=decode_reverse_distance_six (natCode xs) (natCode ys) (by simpa [natCode] using hl)
  have h2:=cols_rows_dist_le (decodeReverse (natCode xs)) (decodeReverse (natCode ys))
    (by simpa [decode_reverse_length,natCode] using hl)
    (decode_reverse_valid _) (decode_reverse_valid _)
  unfold reverseDecodeNat natOutDist outDist
  omega
theorem reverseCoding_six (n:Nat):
    ∀xs ys,xs.length=n→ys.length=n→
      quotDist xs ys≤6*natOutDist ((reverseCoding n).f xs) ((reverseCoding n).f ys):=by
  intro xs ys hx hy
  have h1:=quotient_le_decoded xs ys
  have h2:=decodedNat_six (reverseNat xs) (reverseNat ys) (by simpa [reverseNat_length] using hx.trans hy.symm)
  change quotDist xs ys≤6*natOutDist (reverseNat xs) (reverseNat ys)
  omega
theorem constructed_three_sharp :
    IsLeast {D:Int | ∀xs ys,xs.length=3→ys.length=3→
      quotDist xs ys≤D*natOutDist ((reverseCoding 3).f xs) ((reverseCoding 3).f ys)} 6:=by
  refine ⟨reverseCoding_six 3,?_⟩
  intro D h
  have hh:=h x3 y3 (by decide) (by decide)
  change quotDist x3 y3≤D*natOutDist (reverseNat x3) (reverseNat y3) at hh
  have hc:=three_bound_four_fails_for_this_map
  rw [hc.2.2.1,hc.2.2.2,mul_one] at hh
  exact hh
end HLHalf.ReverseSix
