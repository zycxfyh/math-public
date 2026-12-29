import HLHalfCompare

namespace HLHalf

-- Separate inverse instability of the *new* bijection, not of all bijections.
def Ainv (m:Nat)(k:Int):List (Int×Int):=padded m [(k,-k),(k,-k)]
def Binv (m:Nat)(k:Int):List (Int×Int):=padded m [(k,-k),(-k,k)]

theorem inverse_input_distance(m:Nat)(k:Int)(hk:0<k):
    quotDist (Ainv m k) (Binv m k)=4*k:=by
  unfold quotDist Ainv Binv
  rw [swap_padding]
  rw [dist_same_zeros _ _ (by simp),dist_same_zeros _ _ (by simp)]
  simp only [rowDist,List.zipWith,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    swapPair,pairDist,Prod.fst,Prod.snd,ab,max_def,min_def]
  omega

theorem inv_enc_A(m:Nat)(k:Int)(hk:0<k):
    encode (rowsToCols (Ainv m k))=
       [(0,k),(0,2*k)]++List.replicate m (0,0):=by
  have hcols:rowsToCols (Ainv m k)=[(0,2*k),(0,2*k)]++List.replicate m (0,0):=by
    simp [rowsToCols,Ainv,padded,show k-(-k)=2*k by omega] <;> omega
  rw [hcols]
  unfold encode
  have hp:0<2*k:=by omega
  have hn:2*k≠0:=by omega
  have ha:ab (2*k)=2*k:=abs_k _ hp
  simp [run,encStep,sg,minusFlag,hp,hn,ha,show 2*k/2=k by omega,enc_zero_suffix]

theorem inv_enc_B(m:Nat)(k:Int)(hk:0<k):
    encode (rowsToCols (Binv m k))=
       [(0,k),(0,2*k-1)]++List.replicate m (0,0):=by
  have hcols:rowsToCols (Binv m k)=[(0,2*k),(0,-(2*k))]++List.replicate m (0,0):=by
    simp [rowsToCols,Binv,padded,show k-(-k)=2*k by omega,show -k-k= -(2*k) by omega] <;> omega
  rw [hcols]
  unfold encode
  have hp:0<2*k:=by omega
  have hn:2*k≠0:=by omega
  have hneg:¬0< -(2*k):=by omega
  have hnn:-(2*k)≠0:=by omega
  have ha:ab (2*k)=2*k:=abs_k _ hp
  simp [run,encStep,sg,minusFlag,hp,hn,hneg,hnn,ha,ab_neg,show 2*k/2=k by omega,enc_zero_suffix] <;> omega

theorem inverse_code_distance(m:Nat)(k:Int)(hk:0<k):
    natOutDist (encodeNat (Ainv m k)) (encodeNat (Binv m k))=1:=by
  rw [new_metric_nat,inv_enc_A m k hk,inv_enc_B m k hk]
  change rowDist (padded m [(0,k),(0,2*k)]) (padded m [(0,k),(0,2*k-1)])=_
  rw [dist_same_zeros _ _ (by simp)]
  simp [rowDist,pairDist,ab] <;> omega

theorem no_uniform_inverse_Lipschitz(m:Nat)(C:Int):
    ∃ xs ys:List (Int×Int),xs.length=m+2 ∧ ys.length=m+2 ∧
      natOutDist (encodeNat xs) (encodeNat ys)=1 ∧
      quotDist xs ys>C*natOutDist (encodeNat xs) (encodeNat ys):=by
  let k:=max 1 (C+1)
  have hk:0<k:=by dsimp [k]; omega
  refine ⟨Ainv m k,Binv m k,?_,?_,inverse_code_distance m k hk,?_⟩
  · simp [Ainv,padded]
  · simp [Binv,padded]
  rw [inverse_input_distance m k hk,inverse_code_distance m k hk]
  dsimp [k]
  omega

#print axioms no_uniform_inverse_Lipschitz
end HLHalf
