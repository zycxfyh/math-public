import HLHalfResult

namespace HLHalf

-- Nat-valued codomain uses its usual integer-valued L1 metric.
def natOutDist (xs ys:List (Int×Nat)):Int:=outDist (natCode xs) (natCode ys)

theorem new_metric_nat(xs ys:List (Int×Int)):
    natOutDist (encodeNat xs) (encodeNat ys)=
      outDist (encode (rowsToCols xs)) (encode (rowsToCols ys)):=by
  unfold natOutDist encodeNat
  have hx:allCode (encode (rowsToCols xs)):=run_enc_valid none _
  have hy:allCode (encode (rowsToCols ys)):=run_enc_valid none _
  rw [nat_code_roundtrip _ hx,nat_code_roundtrip _ hy]

theorem original_no_uniform_Lipschitz(m:Nat)(C:Int):
    ∃ xs ys:List (Int×Int),xs.length=m+2 ∧ ys.length=m+2 ∧
      quotDist xs ys=1 ∧
      natOutDist (encodeNat xs) (encodeNat ys)>C*quotDist xs ys:=by
  obtain ⟨xs,ys,hx,hy,hd,hc⟩:=no_uniform_Lipschitz m C
  exact ⟨xs,ys,hx,hy,hd,by rwa [new_metric_nat]⟩

-- The previously described first-sign-discount rule, defined from public
-- mathematical specification alone. This does not use private source.
def oldStep(q:State)(x:Col):State×Coded:=
  if x.2=0 then (q,(x.1,0)) else
    (some (sg x.2),(x.1,ab x.2-
      match q with
      | none=>1
      | some b=>minusFlag b x.2))

def oldEncode(xs:List Col):List Coded:=run oldStep none xs

theorem old_zero_suffix(q:State)(m:Nat):
    run oldStep q (List.replicate m ((0,0):Col))=List.replicate m (0,0):=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [List.replicate_succ,run,oldStep,ih]

theorem old_A(m:Nat)(k:Int)(hk:0<k):
    oldEncode (rowsToCols (A m k))=
      [(0,0),(0,2*k-1)]++List.replicate m (0,0):=by
  have hcols:rowsToCols (A m k)=[(0,0),(0,2*k)]++List.replicate m (0,0):=by
    simp [rowsToCols,A,padded,show k-(-k)=2*k by omega] <;> omega
  rw [hcols]
  unfold oldEncode
  have hp:0<2*k:=by omega
  have hn:2*k≠0:=by omega
  have ha:ab (2*k)=2*k:=abs_k _ hp
  simp [run,oldStep,sg,hp,hn,hk,ha,old_zero_suffix]

theorem old_B(m:Nat)(k:Int)(hk:0<k):
    oldEncode (rowsToCols (B m k))=
      [(1,0),(0,2*k)]++List.replicate m (0,0):=by
  have hcols:rowsToCols (B m k)=[(1,1),(0,2*k)]++List.replicate m (0,0):=by
    simp [rowsToCols,B,padded,show k-(-k)=2*k by omega] <;> omega
  rw [hcols]
  unfold oldEncode
  have hp:0<2*k:=by omega
  have hn:2*k≠0:=by omega
  have ha:ab (2*k)=2*k:=abs_k _ hp
  simp [run,oldStep,sg,minusFlag,hp,hn,hk,ha,ab,old_zero_suffix] <;> omega

theorem old_counter_distance(m:Nat)(k:Int)(hk:0<k):
    outDist (oldEncode (rowsToCols (A m k))) (oldEncode (rowsToCols (B m k)))=2:=by
  rw [old_A m k hk,old_B m k hk]
  change rowDist (padded m [(0,0),(0,2*k-1)]) (padded m [(1,0),(0,2*k)])=_
  rw [dist_same_zeros _ _ (by simp)]
  simp [rowDist,pairDist,ab] <;> omega

theorem one_actual_code(a:Int×Int):natCode (encodeNat [a])=[oneCode a]:=by
  unfold encodeNat
  have h:allCode (encode (rowsToCols [a])):=run_enc_valid none _
  rw [nat_code_roundtrip _ h]
  rcases a with ⟨u,v⟩
  by_cases h:u-v=0
  · simp [encode,rowsToCols,run,encStep,oneCode,h,ab]
  · simp [encode,rowsToCols,run,encStep,oneCode,h]

theorem n1_actual_dist(a b:Int×Int):
    quotDist [a] [b]=oneDist a b ∧
    natOutDist (encodeNat [a]) (encodeNat [b])=pairDist (oneCode a) (oneCode b):=by
  constructor
  · simp [quotDist,rowDist,oneDist]
  · rw [natOutDist,one_actual_code,one_actual_code]
    simp [outDist,rowDist]

theorem n1_actual_two_bounds(a b:Int×Int):
    natOutDist (encodeNat [a]) (encodeNat [b])≤2*quotDist [a] [b] ∧
    quotDist [a] [b]≤2*natOutDist (encodeNat [a]) (encodeNat [b]):=by
  obtain ⟨h1,h2⟩:=n1_actual_dist a b
  rw [h1,h2]
  exact ⟨one_forward a b,one_reverse a b⟩

#print axioms n1_actual_two_bounds
#print axioms original_no_uniform_Lipschitz
#print axioms old_counter_distance
end HLHalf
