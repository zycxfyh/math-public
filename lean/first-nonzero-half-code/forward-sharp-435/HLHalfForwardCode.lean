import HLHalfForwardState

/- UNCOMPILED candidate. The boundary shift makes the entire signed orbit
   available to a fixed first-column halving without losing surjectivity. -/
namespace HLHalf.ForwardCode
open HLHalf HLHalf.ForwardState

def unhead (s e f : Int) : Int := 2*e+parity s+(if parity s=0 then 2*f else 0)

def encodeStable : List Col → List Coded
  | [] => []
  | (s,d)::xs =>
    let q:=qHead d xs
    (s,headCode d q (final q xs))::tailEnc q xs

def tailDec (xs : List Coded) : List Col := run (decStep true) (some true) xs
def decodeStable : List Coded → List Col
  | [] => []
  | (s,e)::ys =>
    let xs:=tailDec ys
    (s,unhead s e (charge true (final true xs)))::xs

theorem unhead_nonneg (s e : Int) (q r : Bool) (he:0≤e) :
    0≤unhead s e (charge q r) := by
  have hp:=parity_range s
  rcases charge_range q r with h|h <;> unfold unhead <;> split_ifs <;> omega

theorem unhead_valid (s e f : Int) : valid (s,unhead s e f) := by
  simp only [valid,Prod.fst,Prod.snd,unhead,parity]
  split_ifs <;> omega

theorem unhead_zero_charge (s e:Int)(q r : Bool)(he:0≤e)
    (h:unhead s e (charge q r)=0) : q=r := by
  have hp:=parity_range s
  by_contra hh
  simp only [unhead,charge,if_neg hh] at h
  split_ifs at h <;> omega

theorem unhead_head (s d : Int) (q r : Bool) (h:valid (s,d)) :
    unhead s (headCode d q r) (charge q r)=ab d := by
  have hh:=parity_ab d
  change parity s=parity d at h
  rcases charge_range q r with hc|hc <;>
    unfold unhead headCode parity at * <;> split_ifs <;> omega

theorem head_unhead (s e:Int)(q r : Bool)(he:0≤e) :
    headCode (unhead s e (charge q r)) q r=e := by
  have ha:=unhead_nonneg s e q r he
  have hab:ab (unhead s e (charge q r))=unhead s e (charge q r):=by
    unfold ab
    omega
  have hp:=parity_range s
  rcases charge_range q r with hc|hc <;>
    unfold headCode <;> rw [hab] <;> unfold unhead parity at * <;>
    split_ifs <;> omega

theorem final_fixed (q : Bool) (xs:List Col) (h:xs.map flip=xs) :
    final q xs=q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,d⟩
    have hp:flip (s,d)=(s,d) ∧ xs.map flip=xs:=List.cons.inj h
    have hd:d=0:=by
      have hh:=congrArg Prod.snd hp.1
      simp [flip] at hh
      omega
    simpa [final,move,hd] using ih q hp.2

theorem head_flip_or_fixed (d:Int)(xs:List Col) :
    qHead (-d) (xs.map flip)=!(qHead d xs) ∨
      (d=0 ∧ xs.map flip=xs) := by
  by_cases hd:d=0
  · rcases final_agree_or_fixed true false xs with h|h
    · left
      subst d
      have hf:=final_flip false xs
      simpa [qHead,←h] using hf
    · exact Or.inr ⟨hd,h⟩
  · left
    have hn:-d≠0:=by omega
    simp [qHead,hd,hn,sg_neg hd]

theorem encode_flip_stable (xs:List Col) : encodeStable (xs.map flip)=encodeStable xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rcases x with ⟨s,d⟩
    rcases head_flip_or_fixed d xs with h|⟨hd,h⟩
    · have hh:tailEnc (!(qHead d xs)) (xs.map flip)=tailEnc (qHead d xs) xs:=by
        simpa [tailEnc,flipState] using enc_flip (some (qHead d xs)) xs
      simp [encodeStable,flip,h,headCode,final_flip,charge_neg,ab_neg,hh]
    · simp [flip,hd,h]

theorem encode_stable_valid (xs : List Col) : allCode (encodeStable xs) := by
  cases xs with
  | nil => simp [encodeStable,allCode]
  | cons x xs =>
    rcases x with ⟨s,d⟩
    intro y hy
    simp only [encodeStable,List.mem_cons] at hy
    rcases hy with rfl|hy
    · change 0≤headCode d (qHead d xs) (final (qHead d xs) xs)
      apply head_nonneg
      intro h
      subst d
      exact (head_zero_final xs).symm
    · exact run_enc_valid _ _ y hy

theorem decode_stable_valid (ys : List Coded)(h:allCode ys) :
    allValid (decodeStable ys) := by
  cases ys with
  | nil => simp [decodeStable,allValid]
  | cons y ys =>
    rcases y with ⟨s,e⟩
    have ht:allCode ys:=fun z hz=>h z (by simp [hz])
    intro z hz
    simp only [decodeStable,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact unhead_valid _ _ _
    · exact run_dec_valid true (some true) ys ht z hz

theorem encode_decode_stable (ys : List Coded)(h:allCode ys) :
    encodeStable (decodeStable ys)=ys := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    rcases y with ⟨s,e⟩
    have he:0≤e:=h (s,e) (by simp)
    have ht:allCode ys:=fun z hz=>h z (by simp [hz])
    let xs:=tailDec ys
    let r:=final true xs
    let m:=unhead s e (charge true r)
    have hm:0≤m:=unhead_nonneg s e true r he
    have hq:qHead m xs=true:=by
      by_cases hz:m=0
      · have hr:true=r:=unhead_zero_charge s e true r he hz
        simpa [qHead,hz,r] using hr.symm
      · have hp:0<m:=by omega
        simp [qHead,hz,sg,hp]
    have hd:headCode m true r=e:=head_unhead s e true r he
    have hc:tailEnc true xs=ys:=run_right true (some true) ys ht
    change (s,headCode m (qHead m xs) (final (qHead m xs) xs))::tailEnc (qHead m xs) xs=(s,e)::ys
    rw [hq]
    change (s,headCode m true r)::tailEnc true xs=(s,e)::ys
    rw [hd,hc]

theorem decode_encode_chosen_true (s d : Int)(xs : List Col)
    (h:allValid ((s,d)::xs))(hq:qHead d xs=true) :
    decodeStable (encodeStable ((s,d)::xs))=(s,d)::xs := by
  have hx:valid (s,d):=h _ (by simp)
  have ht:allValid xs:=fun x hx=>h x (by simp [hx])
  have hd:tailDec (tailEnc true xs)=xs:=by
    exact run_left true (some true) xs ht (by simp)
  have hh:0≤d:=by
    by_cases hz:d=0
    · omega
    · have hp:sg d=true:=by simpa [qHead,hz] using hq
      simp [sg] at hp
      omega
  have hab:ab d=d:=by unfold ab; omega
  have hu:=unhead_head s d true (final true xs) hx
  simp only [encodeStable,hq,decodeStable,hd]
  rw [hu,hab]

theorem decode_encode_stable (xs : List Col)(h:allValid xs) :
    orbit (decodeStable (encodeStable xs)) xs := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x xs =>
    rcases x with ⟨s,d⟩
    cases hq:qHead d xs with
    | true => exact Or.inl (decode_encode_chosen_true s d xs h hq)
    | false =>
      have hq':qHead (-d) (xs.map flip)=true:=by
        rcases head_flip_or_fixed d xs with hh|⟨hh,hf⟩
        · simpa [hq] using hh
        · have hx:final true xs=true:=final_fixed true xs hf
          simp [qHead,hh,hx] at hq
      have hv:allValid (((s,d)::xs).map flip):=by
        intro y hy
        obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
        exact flip_valid (h _ hx)
      have ht:decodeStable (encodeStable ((s,-d)::xs.map flip))=(s,-d)::xs.map flip:=
        decode_encode_chosen_true s (-d) (xs.map flip) (by simpa [flip] using hv) hq'
      right
      change decodeStable (encodeStable ((s,d)::xs))=((s,d)::xs).map flip
      rw [←encode_flip_stable ((s,d)::xs)]
      simpa [flip] using ht

theorem flip_involution (xs : List Col) : (xs.map flip).map flip=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨s,d⟩; simp [flip,ih]

theorem encode_stable_eq_iff (xs ys : List Col)(hx:allValid xs)(hy:allValid ys) :
    encodeStable xs=encodeStable ys ↔ orbit xs ys := by
  constructor
  · intro h
    have h1:=decode_encode_stable xs hx
    have h2:=decode_encode_stable ys hy
    rw [h] at h1
    unfold orbit at *
    rcases h1 with a|a <;> rcases h2 with b|b
    · exact Or.inl (a.symm.trans b)
    · exact Or.inr (a.symm.trans b)
    · right
      have hh:=congrArg (List.map flip) (a.symm.trans b)
      change (xs.map flip).map flip=ys.map flip at hh
      rw [flip_involution] at hh
      exact hh
    · left
      have hh:=congrArg (List.map flip) (a.symm.trans b)
      change (xs.map flip).map flip=(ys.map flip).map flip at hh
      rw [flip_involution,flip_involution] at hh
      exact hh
  · intro h
    rcases h with rfl|h
    · rfl
    · rw [h,encode_flip_stable]

theorem encode_stable_length (xs:List Col):(encodeStable xs).length=xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => rcases x with ⟨s,d⟩; simp [encodeStable,tailEnc,run_length]

theorem decode_stable_length (xs:List Coded):(decodeStable xs).length=xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs => rcases x with ⟨s,e⟩; simp [decodeStable,tailDec,run_length]

theorem tail_fst (q:Bool)(xs:List Col):(tailEnc q xs).map Prod.fst=xs.map Prod.fst := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,d⟩
    rw [tailEnc_cons]
    simp [ih]

theorem encode_stable_fst (xs:List Col):(encodeStable xs).map Prod.fst=xs.map Prod.fst := by
  cases xs with
  | nil => rfl
  | cons x xs => rcases x with ⟨s,d⟩; simp [encodeStable,tail_fst]
end HLHalf.ForwardCode
