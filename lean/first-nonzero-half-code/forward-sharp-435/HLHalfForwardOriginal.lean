import HLHalfForwardCode

/- UNCOMPILED candidate. State-potential budget gives the exact original
   sum-preserving coding a dimension-independent forward constant 2. -/
namespace HLHalf.ForwardOriginal
open HLHalf HLHalf.Fiber HLHalf.ForwardState HLHalf.ForwardCode

theorem encode_stable_distance (xs ys : List Col)(h:xs.length=ys.length) :
    rowDist (encodeStable xs) (encodeStable ys)≤rowDist xs ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => decide
    | cons y ys => simp at h
  | cons x xs =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases x with ⟨s,d⟩
      rcases y with ⟨t,e⟩
      have hl:xs.length=ys.length:=by simpa using h
      let q:=qHead d xs
      let p:=qHead e ys
      let r:=final q xs
      let z:=final p ys
      have hd:d=0→q=r:=by intro hh; subst d; exact (head_zero_final xs).symm
      have he:e=0→p=z:=by intro hh; subst e; exact (head_zero_final ys).symm
      have hq:d≠0→q=sg d:=by intro hh; simp [q,qHead,hh]
      have hp:e≠0→p=sg e:=by intro hh; simp [p,qHead,hh]
      have hb:=head_budget d e q p r z hd he hq hp
      have ht:=tail_budget q p xs ys hl
      change pairDist (s,headCode d q r) (t,headCode e p z)+
        rowDist (tailEnc q xs) (tailEnc p ys)≤pairDist (s,d) (t,e)+rowDist xs ys
      change rowDist (tailEnc q xs) (tailEnc p ys)+charge r z≤
        rowDist xs ys+charge q p at ht
      simp only [pairDist,Prod.fst,Prod.snd]
      omega

theorem cols_distance_le (xs ys : List (Int×Int)) :
    rowDist (rowsToCols xs) (rowsToCols ys)≤2*rowDist xs ys := by
  induction xs generalizing ys with
  | nil => simp [rowsToCols,rowDist]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rowsToCols,rowDist]
    | cons y ys =>
      rcases x with ⟨u,v⟩
      rcases y with ⟨r,t⟩
      have h1:=abs_le_add (u-r) (v-t)
      have h2:=abs_le_add (u-r) (-(v-t))
      rw [ab_neg] at h2
      have h3:=ih ys
      change ab (u+v-(r+t))+ab (u-v-(r-t))+
        rowDist (rowsToCols xs) (rowsToCols ys)≤
        2*(ab (u-r)+ab (v-t)+rowDist xs ys)
      rw [show u+v-(r+t)=u-r+(v-t) by omega,
          show u-v-(r-t)=u-r+(-(v-t)) by omega]
      omega

def stableNat (xs : List (Int×Int)) : List (Int×Nat) :=
  codeNat (encodeStable (rowsToCols xs))
def stableDecodeNat (ys : List (Int×Nat)) : List (Int×Int) :=
  colsToRows (decodeStable (natCode ys))

theorem stableNat_length (xs:List (Int×Int)):(stableNat xs).length=xs.length := by
  simp [stableNat,codeNat,rowsToCols,encode_stable_length]

theorem stableDecodeNat_length (ys:List (Int×Nat)):(stableDecodeNat ys).length=ys.length := by
  simp [stableDecodeNat,colsToRows,natCode,decode_stable_length]

theorem stableNat_sums (xs:List (Int×Int)):(stableNat xs).map Prod.fst=sums xs := by
  have h:(codeNat (encodeStable (rowsToCols xs))).map Prod.fst=
      (encodeStable (rowsToCols xs)).map Prod.fst:=by
    simp [codeNat,List.map_map,Function.comp_def]
  unfold stableNat
  rw [h,encode_stable_fst]
  simp [rowsToCols,sums,List.map_map,Function.comp_def]

theorem stableNat_right (ys:List (Int×Nat)):stableNat (stableDecodeNat ys)=ys := by
  have hv:=decode_stable_valid (natCode ys) (nats_valid ys)
  unfold stableNat stableDecodeNat
  rw [col_row_right _ hv,encode_decode_stable _ (nats_valid ys),code_nat_roundtrip]

theorem stableNat_orbit (xs ys : List (Int×Int)) :
    stableNat xs=stableNat ys ↔ rowOrbit xs ys := by
  have hxc:=encode_stable_valid (rowsToCols xs)
  have hyc:=encode_stable_valid (rowsToCols ys)
  constructor
  · intro h
    have hc:=congrArg natCode h
    unfold stableNat at hc
    rw [nat_code_roundtrip _ hxc,nat_code_roundtrip _ hyc] at hc
    rcases (encode_stable_eq_iff _ _ (row_cols_valid xs) (row_cols_valid ys)).mp hc with h|h
    · left; simpa [col_row_left] using congrArg colsToRows h
    · right; simpa [col_flip_row,col_row_left] using congrArg colsToRows h
  · intro h
    apply congrArg codeNat
    apply (encode_stable_eq_iff _ _ (row_cols_valid xs) (row_cols_valid ys)).mpr
    rcases h with h|h
    · left; exact congrArg rowsToCols h
    · right; rw [h,row_flip_col]

theorem stableNat_onto (n : Nat)(ys : List (Int×Nat))(hy:ys.length=n) :
    ∃ xs:List (Int×Int),xs.length=n ∧ stableNat xs=ys :=
  ⟨stableDecodeNat ys,(stableDecodeNat_length ys).trans hy,stableNat_right ys⟩

def stableCoding (n : Nat):Coding n where
  f:=stableNat
  length_f:=fun xs h=>(stableNat_length xs).trans h
  preserves_sum:=fun xs _=>stableNat_sums xs
  orbit_exact:=fun xs ys _ _=>stableNat_orbit xs ys
  onto:=stableNat_onto n

theorem stableNat_direct (xs ys:List (Int×Int))(h:xs.length=ys.length) :
    natOutDist (stableNat xs) (stableNat ys)≤2*rowDist xs ys := by
  unfold natOutDist stableNat outDist
  rw [nat_code_roundtrip _ (encode_stable_valid _),nat_code_roundtrip _ (encode_stable_valid _)]
  have h1:=encode_stable_distance (rowsToCols xs) (rowsToCols ys) (by simpa [rowsToCols] using h)
  have h2:=cols_distance_le xs ys
  omega

theorem stableNat_forward (xs ys:List (Int×Int))(h:xs.length=ys.length) :
    natOutDist (stableNat xs) (stableNat ys)≤2*quotDist xs ys := by
  have h1:=stableNat_direct xs ys h
  have h2:=stableNat_direct xs (exchanged ys) (by simpa [exchanged] using h)
  have hs:stableNat (exchanged ys)=stableNat ys:=(stableNat_orbit _ _).mpr (Or.inr rfl)
  rw [hs] at h2
  change natOutDist (stableNat xs) (stableNat ys)≤2*rowDist xs (ys.map swapPair) at h2
  unfold quotDist
  omega

theorem stableCoding_forward (n : Nat) :
    ∀ xs ys,xs.length=n→ys.length=n→
      natOutDist ((stableCoding n).f xs) ((stableCoding n).f ys)≤2*quotDist xs ys := by
  intro xs ys hx hy
  exact stableNat_forward xs ys (hx.trans hy.symm)
end HLHalf.ForwardOriginal
