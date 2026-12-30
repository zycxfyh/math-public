import HLHalfReverseOriginal
import HLOrbitGridOriginal

/- UNCOMPILED candidate: sharper constructive inverse upper bound at n=2.
   This does NOT assert a universal lower bound4 for all other encoders. -/
namespace HLHalf.ReverseTwo
open HLHalf HLHalf.Fiber HLHalf.ReverseWalk HLHalf.ReverseCode
open HLHalf.ReverseMetric HLHalf.ReverseOriginal

theorem first_one_negative (s d:Int):firstSign [(s,d)]=false ↔ d<0 := by
  by_cases h:d=0
  · simp [firstSign,h]
  · simp [firstSign,h,sg] <;> omega

theorem extra_two (s t a b:Int):
    extra s (delta a [(t,b)])=(if parity s=0 ∧ b<a then 1 else 0) := by
  have h:firstSign (delta a [(t,b)])=false ↔ b<a := by
    change firstSign [(t,2*(b-a)+parity t)]=false ↔ b<a
    rw [first_one_negative]
    have hp:=parity_range t
    omega
  unfold extra
  simp [h]

theorem head_two_formula (s t a b:Int):
    dHead s (level a [(t,b)]) (delta a [(t,b)])=
      2*min a (b+1-parity s)+parity s := by
  have hp:=parity_range s
  unfold dHead
  rw [extra_two]
  change 2*(min a b+(if parity s=0 ∧ b<a then 1 else 0))+parity s=
    2*min a (b+1-parity s)+parity s
  by_cases h:parity s=0 <;> by_cases hb:b<a <;> simp [h,hb] <;> omega

theorem head_two_budget (s t a b c d:Int):
    ab ((2*min a (b+1-parity s)+parity s)-
        (2*min c (d+1-parity t)+parity t))≤
      2*(ab (a-c)+ab (b-d))+ab (s-t) := by
  have hs:=parity_range s
  have ht:=parity_range t
  have hp:=parity_distance s t
  unfold ab at *
  omega

theorem tail_two_budget (s t a b c d:Int):
    ab (2*(b-a)+parity s-(2*(d-c)+parity t))≤
      2*(ab (a-c)+ab (b-d))+ab (s-t) := by
  have hp:=parity_distance s t
  unfold ab at *
  omega

theorem decode_two_explicit (s t u v a b c d:Int):
    rowDist (decodeReverse [(s,a),(t,b)]) (decodeReverse [(u,c),(v,d)])≤
      4*rowDist [(s,a),(t,b)] [(u,c),(v,d)] := by
  have h1:=head_two_budget s u a b c d
  have h2:=tail_two_budget t v a b c d
  have h3:=ab_nonneg (s-u)
  have h4:=ab_nonneg (t-v)
  change ab (s-u)+
    ab (dHead s (level a [(t,b)]) (delta a [(t,b)])-
      dHead u (level c [(v,d)]) (delta c [(v,d)]))+
    (ab (t-v)+ab (2*(b-a)+parity t-(2*(d-c)+parity v))+0)≤
    4*(ab (s-u)+ab (a-c)+(ab (t-v)+ab (b-d)+0))
  rw [head_two_formula,head_two_formula]
  omega

theorem length_two {α : Type}(xs:List α)(h:xs.length=2):∃ x y,xs=[x,y] := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y xs =>
      have hz:xs=[]:=by simpa using h
      subst xs
      exact ⟨x,y,rfl⟩

theorem decode_two_dist (xs ys:List Coded)(hx:xs.length=2)(hy:ys.length=2):
    rowDist (decodeReverse xs) (decodeReverse ys)≤4*rowDist xs ys := by
  obtain ⟨⟨s,a⟩,⟨t,b⟩,rfl⟩:=length_two xs hx
  obtain ⟨⟨u,c⟩,⟨v,d⟩,rfl⟩:=length_two ys hy
  exact decode_two_explicit s t u v a b c d

theorem decodedNat_two (xs ys:List (Int×Nat))(hx:xs.length=2)(hy:ys.length=2):
    rowDist (reverseDecodeNat xs) (reverseDecodeNat ys)≤4*natOutDist xs ys := by
  have h1:=decode_two_dist (natCode xs) (natCode ys)
    (by simpa [natCode] using hx) (by simpa [natCode] using hy)
  have h2:=cols_rows_dist_le (decodeReverse (natCode xs)) (decodeReverse (natCode ys))
    (by simpa [decode_reverse_length,natCode] using hx.trans hy.symm)
    (decode_reverse_valid _) (decode_reverse_valid _)
  unfold reverseDecodeNat natOutDist outDist
  omega

theorem reverseCoding_two :
    ∀ xs ys,xs.length=2→ys.length=2→
      quotDist xs ys≤4*natOutDist ((reverseCoding 2).f xs) ((reverseCoding 2).f ys) := by
  intro xs ys hx hy
  have h1:=quotient_le_decoded xs ys
  have h2:=decodedNat_two (reverseNat xs) (reverseNat ys)
    (by simpa [reverseNat_length] using hx) (by simpa [reverseNat_length] using hy)
  change quotDist xs ys≤4*natOutDist (reverseNat xs) (reverseNat ys)
  omega

theorem reverseCoding_no_forward {n:Nat}(hn:2≤n)(C:Int)(hC:0≤C)
    (hf:∀ xs ys,xs.length=n→ys.length=n→
      natOutDist ((reverseCoding n).f xs) ((reverseCoding n).f ys)≤C*quotDist xs ys):False :=
  HLHalf.GridOriginal.no_two_sided_list_coding hn (reverseCoding n) C 8 hC (by decide)
    hf (reverseCoding_reverse n)
end HLHalf.ReverseTwo
