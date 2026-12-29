import HLHalfInverse
import HLHalfMetric

namespace HLHalf

-- Actual two-row representation: list of pairs is a zipped pair of equal-length rows.
def encodeNat (xs:List (Int×Int)):List (Int×Nat):=
  codeNat (encode (rowsToCols xs))
def decodeNat (xs:List (Int×Nat)):List (Int×Int):=
  colsToRows (decode (natCode xs))
def rowOrbit(xs ys:List (Int×Int)):Prop:=xs=ys ∨ xs=exchanged ys

theorem row_cols_valid(xs:List (Int×Int)):allValid (rowsToCols xs):=by
  intro x hx
  obtain ⟨⟨u,v⟩,_,rfl⟩:=List.mem_map.mp hx
  exact row_col_parity u v

theorem nats_valid(xs:List (Int×Nat)):allCode (natCode xs):=by
  intro x hx
  obtain ⟨⟨s,e⟩,_,rfl⟩:=List.mem_map.mp hx
  change 0≤(e:Int)
  omega

theorem col_row_left(xs:List (Int×Int)):colsToRows (rowsToCols xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨u,v⟩
    change ((u+v+(u-v))/2,(u+v-(u-v))/2)::colsToRows (rowsToCols xs) = (u,v)::xs
    rw [recover_pair,ih]

theorem col_row_right(xs:List Col)(h:allValid xs):rowsToCols (colsToRows xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨s,d⟩
    have hx:valid (s,d):=h _ (by simp)
    have ht:allValid xs:=fun y hy=>h y (by simp [hy])
    change ((s+d)/2+(s-d)/2,(s+d)/2-(s-d)/2)::rowsToCols (colsToRows xs)=(s,d)::xs
    rw [recover_col s d hx,ih ht]

theorem col_flip_row(xs:List Col):
    colsToRows (xs.map flip)=exchanged (colsToRows xs):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨s,d⟩
    change ((s+(-d))/2,(s-(-d))/2)::colsToRows (xs.map flip)=((s-d)/2,(s+d)/2)::exchanged (colsToRows xs)
    rw [ih]
    congr 1
    apply Prod.ext <;> omega

theorem row_flip_col(xs:List (Int×Int)):
    rowsToCols (exchanged xs)=(rowsToCols xs).map flip:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨u,v⟩
    change (v+u,v-u)::rowsToCols (exchanged xs)=(u+v,-(u-v))::(rowsToCols xs).map flip
    rw [ih]
    congr 1
    apply Prod.ext <;> omega

theorem encodeNat_decodeNat(xs:List (Int×Nat)):encodeNat (decodeNat xs)=xs:=by
  have hv:allValid (decode (natCode xs)):=run_dec_valid true none (natCode xs) (nats_valid xs)
  unfold encodeNat decodeNat
  rw [col_row_right _ hv,encode_decode _ (nats_valid xs),code_nat_roundtrip]

theorem decodeNat_encodeNat(xs:List (Int×Int)):rowOrbit (decodeNat (encodeNat xs)) xs:=by
  unfold decodeNat encodeNat rowOrbit
  have hc:allCode (encode (rowsToCols xs)):=run_enc_valid none (rowsToCols xs)
  rw [nat_code_roundtrip _ hc]
  rcases decode_encode_orbit (rowsToCols xs) (row_cols_valid xs) with h|h
  · left; rw [h,col_row_left]
  · right; rw [h,col_flip_row,col_row_left]

theorem encodeNat_eq_iff_rows(xs ys:List (Int×Int)):
    encodeNat xs=encodeNat ys ↔ rowOrbit xs ys:=by
  have hxc:allCode (encode (rowsToCols xs)):=run_enc_valid none (rowsToCols xs)
  have hyc:allCode (encode (rowsToCols ys)):=run_enc_valid none (rowsToCols ys)
  constructor
  · intro h
    have hc:=congrArg natCode h
    unfold encodeNat at hc
    rw [nat_code_roundtrip _ hxc,nat_code_roundtrip _ hyc] at hc
    rcases (encode_eq_iff_orbit _ _ (row_cols_valid xs) (row_cols_valid ys)).mp hc with h|h
    · left
      simpa [col_row_left] using congrArg colsToRows h
    · right
      simpa [col_flip_row,col_row_left] using congrArg colsToRows h
  · intro h
    apply congrArg codeNat
    apply (encode_eq_iff_orbit _ _ (row_cols_valid xs) (row_cols_valid ys)).mpr
    rcases h with h|h
    · left; exact congrArg rowsToCols h
    · right; rw [h,row_flip_col]

theorem run_length(step:State→α→State×β)(q:State)(xs:List α):
    (run step q xs).length=xs.length:=by
  induction xs generalizing q with
  | nil=>rfl
  | cons x xs ih=>simp [run,ih]

theorem encodeNat_length(xs:List (Int×Int)):(encodeNat xs).length=xs.length:=by
  simp [encodeNat,codeNat,encode,rowsToCols,run_length]
theorem decodeNat_length(xs:List (Int×Nat)):(decodeNat xs).length=xs.length:=by
  simp [decodeNat,colsToRows,decode,natCode,run_length]

-- Exact fixed n: every n-long (Z×N) list has one whole-row orbit as inverse.
theorem fixed_length_surj(n:Nat)(ys:List (Int×Nat))(hy:ys.length=n):
    ∃ xs:List (Int×Int),xs.length=n ∧ encodeNat xs=ys:=by
  exact ⟨decodeNat ys,(decodeNat_length ys).trans hy,encodeNat_decodeNat ys⟩

theorem one_reverse_sharp:oneDist (0,0) (1,-1)=2 ∧
    pairDist (oneCode (0,0)) (oneCode (1,-1))=1:=by
  decide

-- Minimal nontrivial controls: first-sign change / zero-preserving, real orbit.
theorem sample_early_switch:
    encodeNat [(0,0),(3,-3)]=[(0,0),(0,3)] ∧
    encodeNat [(1,0),(3,-3)]=[(1,0),(0,6)]:=by
  decide

#print axioms encodeNat_decodeNat
#print axioms decodeNat_encodeNat
#print axioms encodeNat_eq_iff_rows
#print axioms fixed_length_surj
#print axioms one_dist_exact
#print axioms one_forward
#print axioms one_reverse
#print axioms one_forward_sharp
#print axioms one_reverse_sharp
#print axioms no_uniform_Lipschitz
#print axioms sample_early_switch
end HLHalf
