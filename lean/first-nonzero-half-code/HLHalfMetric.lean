import HLHalfCore

namespace HLHalf

-- All distances are nonnegative Int. Integer quotient metric, whole row swap.
def pairDist (a b:Int×Int):Int:=ab (a.1-b.1)+ab (a.2-b.2)
def swapPair (a:Int×Int):Int×Int:=(a.2,a.1)
def oneDist (a b:Int×Int):Int:=min (pairDist a b) (pairDist a (swapPair b))
def oneCode (a:Int×Int):Int×Int:=(a.1+a.2,ab (a.1-a.2)/2)

theorem abs_pair(a b:Int):ab a+ab b=max (ab (a+b)) (ab (a-b)):=by
  unfold ab
  omega

theorem span_min(a b:Int):min (ab (a-b)) (ab (a+b))=ab (ab a-ab b):=by
  unfold ab
  omega

theorem max_min(a b c:Int):min (max a b) (max a c)=max a (min b c):=by
  omega

-- Sorting aligns the two entries optimally; this is a direct exact identity.
theorem one_dist_exact(a b:Int×Int):
    oneDist a b=max (ab ((a.1+a.2)-(b.1+b.2)))
                     (ab (ab (a.1-a.2)-ab (b.1-b.2))):=by
  rcases a with ⟨u,v⟩
  rcases b with ⟨r,s⟩
  change min (ab (u-r)+ab (v-s)) (ab (u-s)+ab (v-r))=_
  rw [abs_pair (u-r) (v-s),abs_pair (u-s) (v-r)]
  rw [show u-r+(v-s)=u+v-(r+s) by omega,
      show u-s+(v-r)=u+v-(r+s) by omega,
      show u-r-(v-s)=u-v-(r-s) by omega,
      show u-s-(v-r)=u-v+(r-s) by omega,max_min,span_min]

theorem half_distance(a b:Int):
    ab (a/2-b/2)≤ab (a-b):=by
  unfold ab
  omega

theorem parity_distance(a b:Int):
    ab (parity a-parity b)≤ab (a-b):=by
  by_cases h:a=b
  · simp [h,ab]
  · simp only [ab,max_def,parity]
    omega

theorem abs_le_add(a b:Int):ab (a+b)≤ab a+ab b:=by
  unfold ab
  omega

theorem one_forward(a b:Int×Int):pairDist (oneCode a) (oneCode b)≤2*oneDist a b:=by
  rw [one_dist_exact]
  have h:=half_distance (ab (a.1-a.2)) (ab (b.1-b.2))
  simp only [pairDist,oneCode,Prod.fst,Prod.snd]
  omega

theorem one_reverse(a b:Int×Int):oneDist a b≤2*pairDist (oneCode a) (oneCode b):=by
  rw [one_dist_exact]
  have ha:=first_mag (a.1+a.2) (a.1-a.2) (row_col_parity a.1 a.2)
  have hb:=first_mag (b.1+b.2) (b.1-b.2) (row_col_parity b.1 b.2)
  have hp:=parity_distance (a.1+a.2) (b.1+b.2)
  have hs:=ab_nonneg ((a.1+a.2)-(b.1+b.2))
  have hm:=ab_nonneg (ab (a.1-a.2)/2-ab (b.1-b.2)/2)
  simp only [pairDist,oneCode,Prod.fst,Prod.snd]
  simp only [ab,max_def] at *
  omega

theorem one_forward_sharp:oneDist (1,0) (2,0)=1 ∧
    pairDist (oneCode (1,0)) (oneCode (2,0))=2:=by
  decide

-- List of pairs of row coordinates, always compare equal-length lists.
def rowDist (xs ys:List (Int×Int)):Int:=
  (List.zipWith pairDist xs ys).sum
def quotDist (xs ys:List (Int×Int)):Int:=
  min (rowDist xs ys) (rowDist xs (ys.map swapPair))
def outDist (xs ys:List Coded):Int:=rowDist xs ys
def padded (m:Nat)(xs:List (Int×Int)):List (Int×Int):=
  xs ++ List.replicate m (0,0)
def A (m:Nat)(k:Int):List (Int×Int):=padded m [(0,0),(k,-k)]
def B (m:Nat)(k:Int):List (Int×Int):=padded m [(1,0),(k,-k)]

theorem run_enc_append(q:State)(xs ys:List Col):
    run encStep q (xs++ys)=run encStep q xs ++
      run encStep (xs.foldl (fun q x=>(encStep q x).1) q) ys:=by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>simp [run,ih]

theorem enc_zero_suffix(q:State)(m:Nat):
    run encStep q (List.replicate m ((0,0):Col))=List.replicate m ((0,0):Coded):=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp [List.replicate_succ,run,encStep,ih]

theorem dist_same_zeros(xs ys:List (Int×Int))(h:xs.length=ys.length)(m:Nat):
    rowDist (padded m xs) (padded m ys)=rowDist xs ys:=by
  induction xs generalizing ys with
  | nil=>
    cases ys with
    | nil=>induction m with
      | zero=>rfl
      | succ m ih=>simp [padded,rowDist,List.replicate_succ,pairDist,ab,ih]
    | cons y ys=>simp at h
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      have hh:xs.length=ys.length:=by simpa using h
      simpa [padded,rowDist] using congrArg (fun t=>pairDist x y+t) (ih ys hh)

theorem abs_k(k:Int)(hk:0<k):ab k=k:=by
  simp [ab,max_def] <;> omega

theorem swap_padding(xs:List (Int×Int))(m:Nat):
    (padded m xs).map swapPair=padded m (xs.map swapPair):=by
  simp [padded,swapPair]

theorem input_counter_distance(m:Nat)(k:Int)(hk:0<k):quotDist (A m k) (B m k)=1:=by
  unfold quotDist A B
  rw [swap_padding]
  rw [dist_same_zeros _ _ (by simp),dist_same_zeros _ _ (by simp)]
  simp only [rowDist,List.zipWith,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
     swapPair,pairDist,Prod.fst,Prod.snd,ab,max_def,min_def]
  omega

theorem enc_A(m:Nat)(k:Int)(hk:0<k):
    encode (rowsToCols (A m k))=[(0,0),(0,k)]++List.replicate m (0,0):=by
  have hcols:rowsToCols (A m k)=[(0,0),(0,2*k)]++List.replicate m (0,0):=by
    simp [rowsToCols,A,padded,show k-(-k)=2*k by omega] <;> omega
  rw [hcols]
  unfold encode
  have hp:0<2*k:=by omega
  have hn:2*k≠0:=by omega
  have ha:ab (2*k)=2*k:=abs_k _ hp
  simp [run,encStep,sg,hp,hn,hk,ha,show 2*k/2=k by omega,enc_zero_suffix]

theorem enc_B(m:Nat)(k:Int)(hk:0<k):
    encode (rowsToCols (B m k))=[(1,0),(0,2*k)]++List.replicate m (0,0):=by
  have hcols:rowsToCols (B m k)=[(1,1),(0,2*k)]++List.replicate m (0,0):=by
    simp [rowsToCols,B,padded,show k-(-k)=2*k by omega] <;> omega
  rw [hcols]
  unfold encode
  have hp:0<2*k:=by omega
  have hn:2*k≠0:=by omega
  have ha:ab (2*k)=2*k:=abs_k _ hp
  simp [run,encStep,sg,minusFlag,hp,hn,hk,ha,ab,enc_zero_suffix] <;> omega

theorem output_counter_distance(m:Nat)(k:Int)(hk:0<k):
    outDist (encode (rowsToCols (A m k))) (encode (rowsToCols (B m k)))=k+1:=by
  rw [enc_A m k hk,enc_B m k hk]
  change rowDist (padded m [(0,0),(0,k)]) (padded m [(1,0),(0,2*k)])=_
  rw [dist_same_zeros _ _ (by simp)]
  simp [rowDist,pairDist,ab,max_def] <;> omega

-- Explicit dimension m+2 counterexample for every proposed constant.
theorem no_uniform_Lipschitz(m:Nat)(C:Int):
    ∃ xs ys:List (Int×Int),xs.length=m+2 ∧ ys.length=m+2 ∧
      quotDist xs ys=1 ∧
      outDist (encode (rowsToCols xs)) (encode (rowsToCols ys))>C*quotDist xs ys:=by
  let k:=max 1 (C+1)
  have hk:0<k:=by dsimp [k]; omega
  refine ⟨A m k,B m k,?_,?_,input_counter_distance m k hk,?_⟩
  · simp [A,padded]
  · simp [B,padded]
  rw [output_counter_distance m k hk,input_counter_distance m k hk]
  dsimp [k]
  omega

end HLHalf
