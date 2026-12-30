import HLHalfReverseWalk
import HLHalfForwardCode

/- UNCOMPILED inverse-stable coding candidate. The boundary correction
   uses the first nonzero tail sign only when the head difference is zero. -/
namespace HLHalf.ReverseCode
open HLHalf HLHalf.ReverseWalk

def canon (xs:List Col):List Col := if firstSign xs then xs else xs.map flip
def extra (s:Int)(xs:List Col):Int :=
  if parity s=0 ∧ firstSign xs=false then 1 else 0
def dHead (s a:Int)(xs:List Col):Int := 2*(a+extra s xs)+parity s
def mHead (s d:Int)(xs:List Col):Int := d/2-extra s xs
def encodeChosen : List Col → List Coded
  | [] => []
  | (s,d)::xs =>
    let a:=anchor (mHead s d xs) xs
    (s,a)::walk a xs
def encodeReverse (xs:List Col):List Coded := encodeChosen (canon xs)
def decodeReverse : List Coded → List Col
  | [] => []
  | (s,e)::ys =>
    let xs:=delta e ys
    (s,dHead s (level e ys) xs)::xs

theorem first_flip_or_fixed (xs:List Col):
    firstSign (xs.map flip)=!(firstSign xs) ∨ xs.map flip=xs := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    rcases x with ⟨s,d⟩
    by_cases h:d=0
    · rcases ih with hh|hh
      · exact Or.inl (by simpa [firstSign,flip,h] using hh)
      · exact Or.inr (by simp [flip,h,hh])
    · have hn:-d≠0:=by omega
      exact Or.inl (by simp [firstSign,flip,h,hn,sg_neg h])

theorem first_fixed (xs:List Col)(h:xs.map flip=xs):firstSign xs=true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,d⟩
    have hh:flip (s,d)=(s,d) ∧ xs.map flip=xs:=List.cons.inj h
    have hd:d=0:=by
      have h':(-d)=d:=congrArg Prod.snd hh.1
      omega
    simpa [firstSign,hd] using ih hh.2

theorem canon_flip (xs:List Col):canon (xs.map flip)=canon xs := by
  rcases first_flip_or_fixed xs with h|h
  · cases hx:firstSign xs with
    | false =>
      have hh:firstSign (xs.map flip)=true:=by simpa [hx] using h
      simp [canon,hx,hh]
    | true =>
      have hh:firstSign (xs.map flip)=false:=by simpa [hx] using h
      unfold canon
      rw [hh,hx]
      simp only [Bool.false_eq_true,if_false,if_true]
      exact HLHalf.ForwardCode.flip_involution xs
  · rw [h]

theorem canon_first (xs:List Col):firstSign (canon xs)=true := by
  cases h:firstSign xs
  · rcases first_flip_or_fixed xs with hh|hh
    · simpa [canon,h] using hh
    · have hbad:=first_fixed xs hh
      rw [h] at hbad
      contradiction
  · simp [canon,h]

theorem canon_of_first (xs:List Col)(h:firstSign xs=true):canon xs=xs := by
  simp [canon,h]

theorem canon_orbit (xs:List Col):orbit (canon xs) xs := by
  cases h:firstSign xs <;> simp [canon,h,orbit]

theorem canon_valid (xs:List Col)(h:allValid xs):allValid (canon xs) := by
  cases hx:firstSign xs
  · intro z hz
    have hz':z∈xs.map flip:=by simpa [canon,hx] using hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz'
    exact flip_valid (h y hy)
  · simpa [canon,hx] using h

theorem canon_length (xs:List Col):(canon xs).length=xs.length := by
  cases h:firstSign xs <;> simp [canon,h]

theorem canon_fst (xs:List Col):(canon xs).map Prod.fst=xs.map Prod.fst := by
  cases h:firstSign xs <;> simp [canon,h,flip,List.map_map,Function.comp_def]

theorem extra_range (s:Int)(xs:List Col):extra s xs=0 ∨ extra s xs=1 := by
  unfold extra
  split_ifs <;> simp

theorem dHead_nonneg (s a:Int)(xs:List Col)(ha:0≤a):0≤dHead s a xs := by
  have h:=parity_range s
  rcases extra_range s xs with hh|hh <;> unfold dHead <;> omega

theorem dHead_valid (s a:Int)(xs:List Col):valid (s,dHead s a xs) := by
  unfold valid dHead parity
  omega

theorem dHead_first (s a:Int)(xs:List Col)(ha:0≤a):
    firstSign ((s,dHead s a xs)::xs)=true := by
  have hp:=dHead_nonneg s a xs ha
  by_cases h:dHead s a xs=0
  · have hn:parity s=0:=by
      have hp':=parity_range s
      rcases extra_range s xs with hh|hh <;> unfold dHead at h <;> omega
    have hsign:firstSign xs=true:=by
      cases hq:firstSign xs
      · simp [dHead,extra,hn,hq] at h
        omega
      · rfl
    simp [firstSign,h,hsign]
  · have hh:0<dHead s a xs:=by omega
    simp [firstSign,h,sg,hh]

theorem chosen_head_nonneg (s d:Int)(xs:List Col)(h:firstSign ((s,d)::xs)=true):0≤d := by
  by_cases hd:d=0
  · omega
  · have hh:sg d=true:=by simpa [firstSign,hd] using h
    simp [sg] at hh
    omega

theorem mHead_nonneg (s d:Int)(xs:List Col)(h:firstSign ((s,d)::xs)=true)
    (hv:valid (s,d)):0≤mHead s d xs := by
  have hd:=chosen_head_nonneg s d xs h
  unfold mHead extra
  split_ifs with hx
  · have hp:s%2=d%2:=hv
    have hs:s%2=0:=hx.1
    have hd':d≠0:=by
      intro hh
      simpa [firstSign,hh,hx.2] using h
    omega
  · omega

theorem mHead_dHead (s a:Int)(xs:List Col):
    mHead s (dHead s a xs) xs=a := by
  have h:=parity_range s
  unfold mHead dHead
  omega

theorem dHead_mHead (s d:Int)(xs:List Col)(h:valid (s,d)):
    dHead s (mHead s d xs) xs=d := by
  have hp:s%2=d%2:=h
  unfold dHead mHead parity
  omega

theorem encodeChosen_valid (xs:List Col)(hv:allValid xs)(h:firstSign xs=true):
    allCode (encodeChosen xs) := by
  cases xs with
  | nil => simp [encodeChosen,allCode]
  | cons x xs =>
    rcases x with ⟨s,d⟩
    have hh:=mHead_nonneg s d xs h (hv _ (by simp))
    intro y hy
    simp only [encodeChosen,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact anchor_nonneg _ _ hh
    · exact walk_anchor_valid _ _ hh y hy

theorem encode_reverse_valid (xs:List Col)(hv:allValid xs):allCode (encodeReverse xs) :=
  encodeChosen_valid _ (canon_valid xs hv) (canon_first xs)

theorem decode_reverse_valid (xs:List Coded):allValid (decodeReverse xs) := by
  cases xs with
  | nil => simp [decodeReverse,allValid]
  | cons x xs =>
    rcases x with ⟨s,e⟩
    intro y hy
    simp only [decodeReverse,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact dHead_valid _ _ _
    · exact delta_valid _ _ y hy

theorem decode_reverse_first (ys:List Coded)(h:allCode ys):
    firstSign (decodeReverse ys)=true := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    rcases y with ⟨s,e⟩
    have he:0≤e:=h (s,e) (by simp)
    have ht:allCode ys:=fun z hz=>h z (by simp [hz])
    exact dHead_first s (level e ys) (delta e ys) (level_nonneg e ys he ht)

theorem decode_encode_chosen (xs:List Col)(h:allValid xs):
    decodeReverse (encodeChosen xs)=xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rcases x with ⟨s,d⟩
    have hx:valid (s,d):=h _ (by simp)
    have ht:allValid xs:=fun z hz=>h z (by simp [hz])
    let a:=anchor (mHead s d xs) xs
    change (s,dHead s (level a (walk a xs)) (delta a (walk a xs)))::delta a (walk a xs)=(s,d)::xs
    rw [delta_walk a xs ht]
    change (s,dHead s (level (anchor (mHead s d xs) xs) (walk (anchor (mHead s d xs) xs) xs)) xs)::xs=(s,d)::xs
    rw [level_anchor,dHead_mHead s d xs hx]

theorem encode_decode_reverse (ys:List Coded)(h:allCode ys):
    encodeReverse (decodeReverse ys)=ys := by
  have hf:=decode_reverse_first ys h
  unfold encodeReverse
  rw [canon_of_first _ hf]
  cases ys with
  | nil => rfl
  | cons y ys =>
    rcases y with ⟨s,e⟩
    change (s,anchor (mHead s (dHead s (level e ys) (delta e ys)) (delta e ys)) (delta e ys))::
      walk (anchor (mHead s (dHead s (level e ys) (delta e ys)) (delta e ys)) (delta e ys)) (delta e ys)=(s,e)::ys
    rw [mHead_dHead,anchor_delta,walk_delta]

theorem decode_encode_reverse (xs:List Col)(h:allValid xs):
    orbit (decodeReverse (encodeReverse xs)) xs := by
  unfold encodeReverse
  rw [decode_encode_chosen _ (canon_valid xs h)]
  exact canon_orbit xs

theorem encode_reverse_flip (xs:List Col):encodeReverse (xs.map flip)=encodeReverse xs := by
  simp [encodeReverse,canon_flip]

theorem encode_reverse_eq_iff (xs ys:List Col)(hx:allValid xs)(hy:allValid ys):
    encodeReverse xs=encodeReverse ys ↔ orbit xs ys := by
  constructor
  · intro h
    have h1:=decode_encode_reverse xs hx
    have h2:=decode_encode_reverse ys hy
    rw [h] at h1
    unfold orbit at *
    rcases h1 with a|a <;> rcases h2 with b|b
    · exact Or.inl (a.symm.trans b)
    · exact Or.inr (a.symm.trans b)
    · right
      have hh:=congrArg (List.map flip) (a.symm.trans b)
      change (xs.map flip).map flip=ys.map flip at hh
      rw [HLHalf.ForwardCode.flip_involution] at hh
      exact hh
    · left
      have hh:=congrArg (List.map flip) (a.symm.trans b)
      change (xs.map flip).map flip=(ys.map flip).map flip at hh
      rw [HLHalf.ForwardCode.flip_involution,HLHalf.ForwardCode.flip_involution] at hh
      exact hh
  · intro h
    rcases h with rfl|h
    · rfl
    · rw [h,encode_reverse_flip]

theorem encodeChosen_length (xs:List Col):(encodeChosen xs).length=xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => rcases x with ⟨s,d⟩; simp [encodeChosen,walk_length]

theorem encode_reverse_length (xs:List Col):(encodeReverse xs).length=xs.length := by
  simp [encodeReverse,encodeChosen_length,canon_length]

theorem decode_reverse_length (xs:List Coded):(decodeReverse xs).length=xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs=>rcases x with ⟨s,e⟩; simp [decodeReverse,delta_length]

theorem encodeChosen_fst (xs:List Col):(encodeChosen xs).map Prod.fst=xs.map Prod.fst := by
  cases xs with
  | nil => rfl
  | cons x xs=>rcases x with ⟨s,d⟩; simp [encodeChosen,walk_fst]

theorem encode_reverse_fst (xs:List Col):(encodeReverse xs).map Prod.fst=xs.map Prod.fst := by
  simp [encodeReverse,encodeChosen_fst,canon_fst]
end HLHalf.ReverseCode
