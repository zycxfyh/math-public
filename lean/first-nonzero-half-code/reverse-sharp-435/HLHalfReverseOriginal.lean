import HLHalfReverseMetric

/- UNCOMPILED candidate: literal original Coding n and reverse bound8,
   not a forward bound or a two-sided existence assertion. -/
namespace HLHalf.ReverseOriginal
open HLHalf HLHalf.Fiber HLHalf.ReverseWalk HLHalf.ReverseCode HLHalf.ReverseMetric

def reverseNat (xs:List (Int×Int)):List (Int×Nat) :=
  codeNat (encodeReverse (rowsToCols xs))
def reverseDecodeNat (ys:List (Int×Nat)):List (Int×Int) :=
  colsToRows (decodeReverse (natCode ys))

theorem reverseNat_length (xs:List (Int×Int)):(reverseNat xs).length=xs.length := by
  simp [reverseNat,codeNat,rowsToCols,encode_reverse_length]

theorem reverseDecodeNat_length (ys:List (Int×Nat)):(reverseDecodeNat ys).length=ys.length := by
  simp [reverseDecodeNat,colsToRows,natCode,decode_reverse_length]

theorem reverseNat_sums (xs:List (Int×Int)):(reverseNat xs).map Prod.fst=sums xs := by
  have h:(codeNat (encodeReverse (rowsToCols xs))).map Prod.fst=
      (encodeReverse (rowsToCols xs)).map Prod.fst:=by
    simp [codeNat,List.map_map,Function.comp_def]
  unfold reverseNat
  rw [h,encode_reverse_fst]
  simp [rowsToCols,sums,List.map_map,Function.comp_def]

theorem reverseNat_right (ys:List (Int×Nat)):reverseNat (reverseDecodeNat ys)=ys := by
  have hv:=decode_reverse_valid (natCode ys)
  unfold reverseNat reverseDecodeNat
  rw [col_row_right _ hv,encode_decode_reverse _ (nats_valid ys),code_nat_roundtrip]

theorem reverseDecodeNat_orbit (xs:List (Int×Int)):
    rowOrbit (reverseDecodeNat (reverseNat xs)) xs := by
  have hc:=encode_reverse_valid (rowsToCols xs) (row_cols_valid xs)
  unfold reverseDecodeNat reverseNat rowOrbit
  rw [nat_code_roundtrip _ hc]
  rcases decode_encode_reverse (rowsToCols xs) (row_cols_valid xs) with h|h
  · left; rw [h,col_row_left]
  · right; rw [h,col_flip_row,col_row_left]

theorem reverseNat_orbit (xs ys:List (Int×Int)):
    reverseNat xs=reverseNat ys ↔ rowOrbit xs ys := by
  have hxc:=encode_reverse_valid (rowsToCols xs) (row_cols_valid xs)
  have hyc:=encode_reverse_valid (rowsToCols ys) (row_cols_valid ys)
  constructor
  · intro h
    have hc:=congrArg natCode h
    unfold reverseNat at hc
    rw [nat_code_roundtrip _ hxc,nat_code_roundtrip _ hyc] at hc
    rcases (encode_reverse_eq_iff _ _ (row_cols_valid xs) (row_cols_valid ys)).mp hc with h|h
    · left; simpa [col_row_left] using congrArg colsToRows h
    · right; simpa [col_flip_row,col_row_left] using congrArg colsToRows h
  · intro h
    apply congrArg codeNat
    apply (encode_reverse_eq_iff _ _ (row_cols_valid xs) (row_cols_valid ys)).mpr
    rcases h with h|h
    · left; exact congrArg rowsToCols h
    · right; rw [h,row_flip_col]

theorem reverseNat_onto (n:Nat)(ys:List (Int×Nat))(hy:ys.length=n):
    ∃ xs:List (Int×Int),xs.length=n ∧ reverseNat xs=ys :=
  ⟨reverseDecodeNat ys,(reverseDecodeNat_length ys).trans hy,reverseNat_right ys⟩

def reverseCoding (n:Nat):Coding n where
  f:=reverseNat
  length_f:=fun xs h=>(reverseNat_length xs).trans h
  preserves_sum:=fun xs _=>reverseNat_sums xs
  orbit_exact:=fun xs ys _ _=>reverseNat_orbit xs ys
  onto:=reverseNat_onto n

theorem exchanged_invol (xs:List (Int×Int)):exchanged (exchanged xs)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,t⟩
    change (s,t)::exchanged (exchanged xs)=(s,t)::xs
    rw [ih]

theorem rowDist_exchanged_both (xs ys:List (Int×Int)):
    rowDist (exchanged xs) (exchanged ys)=rowDist xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rcases x with ⟨s,t⟩
      rcases y with ⟨a,b⟩
      change ab (t-b)+ab (s-a)+rowDist (exchanged xs) (exchanged ys)=
        ab (s-a)+ab (t-b)+rowDist xs ys
      rw [ih]
      omega

theorem rowDist_exchanged_left (xs ys:List (Int×Int)):
    rowDist (exchanged xs) ys=rowDist xs (exchanged ys) := by
  have h:=rowDist_exchanged_both (exchanged xs) ys
  rw [exchanged_invol] at h
  exact h.symm

theorem quotDist_exchanged_right (xs ys:List (Int×Int)):
    quotDist xs (exchanged ys)=quotDist xs ys := by
  change min (rowDist xs (exchanged ys)) (rowDist xs (exchanged (exchanged ys)))=
    min (rowDist xs ys) (rowDist xs (exchanged ys))
  rw [exchanged_invol]
  omega

theorem quotDist_exchanged_left (xs ys:List (Int×Int)):
    quotDist (exchanged xs) ys=quotDist xs ys := by
  change min (rowDist (exchanged xs) ys) (rowDist (exchanged xs) (exchanged ys))=
    min (rowDist xs ys) (rowDist xs (exchanged ys))
  rw [rowDist_exchanged_left xs ys,rowDist_exchanged_both]
  omega

theorem quotient_le_decoded (xs ys:List (Int×Int)):
    quotDist xs ys≤rowDist (reverseDecodeNat (reverseNat xs)) (reverseDecodeNat (reverseNat ys)) := by
  let u:=reverseDecodeNat (reverseNat xs)
  let v:=reverseDecodeNat (reverseNat ys)
  have hx:rowOrbit u xs:=reverseDecodeNat_orbit xs
  have hy:rowOrbit v ys:=reverseDecodeNat_orbit ys
  have h:quotDist u v=quotDist xs ys:=by
    rcases hx with hx|hx <;> rcases hy with hy|hy <;>
      rw [hx,hy] <;> simp [quotDist_exchanged_left,quotDist_exchanged_right]
  change quotDist xs ys≤rowDist u v
  rw [←h]
  unfold quotDist
  omega

theorem decodedNat_distance (xs ys:List (Int×Nat))(hl:xs.length=ys.length):
    rowDist (reverseDecodeNat xs) (reverseDecodeNat ys)≤8*natOutDist xs ys := by
  have h1:=decode_reverse_distance (natCode xs) (natCode ys)
    (by simpa [natCode] using hl)
  have h2:=cols_rows_dist_le (decodeReverse (natCode xs)) (decodeReverse (natCode ys))
    (by simpa [decode_reverse_length,natCode] using hl)
    (decode_reverse_valid _) (decode_reverse_valid _)
  unfold reverseDecodeNat natOutDist outDist
  omega

theorem reverseNat_reverse (xs ys:List (Int×Int))(hl:xs.length=ys.length):
    quotDist xs ys≤8*natOutDist (reverseNat xs) (reverseNat ys) := by
  have h1:=quotient_le_decoded xs ys
  have h2:=decodedNat_distance (reverseNat xs) (reverseNat ys) (by simpa [reverseNat_length] using hl)
  omega

theorem reverseCoding_reverse (n:Nat):
    ∀ xs ys,xs.length=n→ys.length=n→
      quotDist xs ys≤8*natOutDist ((reverseCoding n).f xs) ((reverseCoding n).f ys) := by
  intro xs ys hx hy
  exact reverseNat_reverse xs ys (hx.trans hy.symm)
end HLHalf.ReverseOriginal
