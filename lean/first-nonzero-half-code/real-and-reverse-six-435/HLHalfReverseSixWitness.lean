import HLHalfReverseSix

/- UNCOMPILED: same explicit n=3 witness padded with zero input columns and
   identical height-one output columns, so the constructed map has exact
   reverse constant six for every n≥3. This is NOT a universal lower bound. -/
namespace HLHalf.ReverseSixWitness
open HLHalf HLHalf.Fiber HLHalf.ReverseWalk HLHalf.ReverseCode HLHalf.ReverseMetric
open HLHalf.ReverseOriginal HLHalf.ReverseAudit HLHalf.ReverseSix

def outX (m:Nat):List (Int×Nat):=[(0,3),(0,0),(0,1)]++List.replicate m (0,1)
def outY (m:Nat):List (Int×Nat):=[(0,3),(0,1),(0,1)]++List.replicate m (0,1)
theorem level_flat (e:Int)(m:Nat):level e (List.replicate m ((0,e):Coded))=e:=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [List.replicate_succ,level,ih]
theorem delta_flat (e:Int)(m:Nat):delta e (List.replicate m ((0,e):Coded))=
    List.replicate m ((0,0):Col):=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [List.replicate_succ,delta,parity,ih]
theorem decode_outX (m:Nat):reverseDecodeNat (outX m)=padded m x3:=by
  have hc:natCode (outX m)=[(0,3),(0,0),(0,1)]++List.replicate m ((0,1):Coded):=by
    simp [outX,natCode]
  unfold reverseDecodeNat
  rw [hc]
  norm_num [decodeReverse,level,delta,level_flat,delta_flat,dHead,extra,parity,firstSign,sg,
    colsToRows,padded,x3]
theorem decode_outY (m:Nat):reverseDecodeNat (outY m)=padded m y3:=by
  have hc:natCode (outY m)=[(0,3),(0,1),(0,1)]++List.replicate m ((0,1):Coded):=by
    simp [outY,natCode]
  unfold reverseDecodeNat
  rw [hc]
  norm_num [decodeReverse,level,delta,level_flat,delta_flat,dHead,extra,parity,firstSign,sg,
    colsToRows,padded,y3]
theorem encode_paddedX (m:Nat):reverseNat (padded m x3)=outX m:=by
  rw [←decode_outX,reverseNat_right]
theorem encode_paddedY (m:Nat):reverseNat (padded m y3)=outY m:=by
  rw [←decode_outY,reverseNat_right]

theorem row_same_suffix (xs ys zs:List Coded)(h:xs.length=ys.length):
    rowDist (xs++zs) (ys++zs)=rowDist xs ys:=by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>exact row_self zs
    | cons y ys=>simp at h
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      change pairDist x y+rowDist (xs++zs) (ys++zs)=pairDist x y+rowDist xs ys
      rw [ih ys (by simpa using h)]
theorem output_pad_dist (m:Nat):natOutDist (outX m) (outY m)=1:=by
  unfold natOutDist outDist outX outY
  simp only [natCode,List.map_append,List.map_replicate]
  rw [row_same_suffix _ _ _ (by decide)]
  decide
theorem input_pad_dist (m:Nat):quotDist (padded m x3) (padded m y3)=6:=by
  unfold quotDist
  rw [swap_padding,dist_same_zeros _ _ (by decide),dist_same_zeros _ _ (by decide)]
  decide
theorem constructed_sharp_from_three (n:Nat)(hn:3≤n):
    IsLeast {D:Int | ∀xs ys,xs.length=n→ys.length=n→
      quotDist xs ys≤D*natOutDist ((reverseCoding n).f xs) ((reverseCoding n).f ys)} 6:=by
  refine ⟨reverseCoding_six n,?_⟩
  intro D h
  obtain ⟨m,rfl⟩:∃ m:Nat,n=3+m:=⟨n-3,by omega⟩
  have h1:(padded m x3).length=3+m:=by simp [padded,x3] <;> omega
  have h2:(padded m y3).length=3+m:=by simp [padded,y3] <;> omega
  have hh:=h _ _ h1 h2
  change quotDist (padded m x3) (padded m y3)≤
    D*natOutDist (reverseNat (padded m x3)) (reverseNat (padded m y3)) at hh
  rw [input_pad_dist,encode_paddedX,encode_paddedY,output_pad_dist,mul_one] at hh
  exact hh
end HLHalf.ReverseSixWitness
