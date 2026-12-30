import HLOrbitFiber

/- UNCOMPILED candidate. Reuse the actual parity decoder/encoder and list metric.
   The one-step state charge is an exact potential, not an empirical bound. -/
namespace HLHalf.ForwardState
open HLHalf

def charge (q p : Bool) : Int := if q=p then 0 else 1
def move (q : Bool) (d : Int) : Bool := if d=0 then q else sg d
def token (q : Bool) (d : Int) : Int := if d=0 then 0 else ab d-minusFlag q d
def final : Bool → List Col → Bool
  | q, [] => q
  | q, x::xs => final (move q x.2) xs
def tailEnc (q : Bool) (xs : List Col) : List Coded := run encStep (some q) xs
def qHead (d : Int) (xs : List Col) : Bool := if d=0 then final true xs else sg d
def headCode (d : Int) (q r : Bool) : Int := (ab d-charge q r)/2

theorem charge_range (q r : Bool) : charge q r=0 ∨ charge q r=1 := by
  cases q <;> cases r <;> decide

theorem charge_neg (q r : Bool) : charge (!q) (!r)=charge q r := by
  cases q <;> cases r <;> decide

theorem charge_lip (q r s : Bool) : ab (charge q r-charge q s)≤charge r s := by
  cases q <;> cases r <;> cases s <;> decide

theorem final_stable (q : Bool) (xs : List Col) :
    final (final q xs) xs=final q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:x.2=0
    · simpa [final,move,h] using ih q
    · simp [final,move,h]

theorem final_flip (q : Bool) (xs : List Col) :
    final (!q) (xs.map flip)=!(final q xs) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,d⟩
    by_cases h:d=0
    · simpa [final,move,flip,h] using ih q
    · have hn:-d≠0:=by omega
      simpa [final,move,flip,h,hn,sg_neg h] using ih (sg d)

theorem final_agree_or_fixed (q p : Bool) (xs : List Col) :
    final q xs=final p xs ∨ xs.map flip=xs := by
  induction xs generalizing q p with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    rcases x with ⟨s,d⟩
    by_cases h:d=0
    · rcases ih q p with h'|h'
      · exact Or.inl (by simpa [final,move,h] using h')
      · exact Or.inr (by simp [flip,h,h'])
    · exact Or.inl (by simp [final,move,h])

theorem head_zero_final (xs : List Col) :
    final (qHead 0 xs) xs=qHead 0 xs := by
  simpa [qHead] using final_stable true xs

theorem step_budget (q p : Bool) (d e : Int) :
    ab (token q d-token p e)+charge (move q d) (move p e)≤
      ab (d-e)+charge q p := by
  cases q <;> cases p <;>
  by_cases hd:d=0 <;> by_cases he:e=0 <;>
  by_cases hdp:0<d <;> by_cases hep:0<e <;>
  simp [token,move,charge,minusFlag,sg,hd,he,hdp,hep,ab] <;> omega

theorem tailEnc_cons (q : Bool) (s d : Int) (xs : List Col) :
    tailEnc q ((s,d)::xs)=(s,token q d)::tailEnc (move q d) xs := by
  by_cases h:d=0 <;> simp [tailEnc,run,encStep,move,token,h]

theorem tail_budget (q p : Bool) (xs ys : List Col) (h:xs.length=ys.length) :
    rowDist (tailEnc q xs) (tailEnc p ys)+charge (final q xs) (final p ys)≤
      rowDist xs ys+charge q p := by
  induction xs generalizing ys q p with
  | nil =>
    cases ys with
    | nil => simp [tailEnc,run,rowDist,final]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases x with ⟨s,d⟩
      rcases y with ⟨t,e⟩
      have hh:xs.length=ys.length:=by simpa using h
      have ht:=ih (q:=move q d) (p:=move p e) (ys:=ys) hh
      have hs:=step_budget q p d e
      rw [tailEnc_cons,tailEnc_cons]
      change pairDist (s,token q d) (t,token p e)+
        rowDist (tailEnc (move q d) xs) (tailEnc (move p e) ys)+
          charge (final (move q d) xs) (final (move p e) ys)≤
        pairDist (s,d) (t,e)+rowDist xs ys+charge q p
      simp only [pairDist,Prod.fst,Prod.snd]
      omega

theorem head_nonneg (d : Int) (q r : Bool) (h:d=0→q=r) :
    0≤headCode d q r := by
  rcases charge_range q r with hc|hc
  · unfold headCode; rw [hc]; have ha:=ab_nonneg d; omega
  · have hd:d≠0:=by
      intro hz
      have :=h hz
      simp [charge,this] at hc
    have ha:=ab_pos hd
    unfold headCode
    omega

theorem head_le_mag_sub_one (d : Int) (q r : Bool) (hd:d≠0) :
    headCode d q r+1≤ab d := by
  have ha:=ab_pos hd
  rcases charge_range q r with h|h <;> unfold headCode <;> omega

theorem head_budget (d e : Int) (q p r s : Bool)
    (hd:d=0→q=r) (he:e=0→p=s)
    (hq:d≠0→q=sg d) (hp:e≠0→p=sg e) :
    ab (headCode d q r-headCode e p s)+charge q p≤ab (d-e)+charge r s := by
  by_cases hqp:q=p
  · subst p
    have h1:=half_distance (ab d-charge q r) (ab e-charge q s)
    have h2:ab (ab d-ab e)≤ab (d-e):=by
      rw [←span_min d e]; omega
    have h3:=charge_lip q r s
    have h4:=abs_le_add (ab d-ab e) (-(charge q r-charge q s))
    rw [ab_neg] at h4
    have h5:ab (ab d-charge q r-(ab e-charge q s))=
        ab (ab d-ab e+(-(charge q r-charge q s))):=by
      congr 1; omega
    rw [←h5] at h4
    rw [show charge q q=0 by simp [charge]]
    change ab ((ab d-charge q r)/2-(ab e-charge q s)/2)+0≤ab (d-e)+charge r s
    omega
  · have hc:charge q p=1:=by simp [charge,hqp]
    have hn:=head_nonneg d q r hd
    have hm:=head_nonneg e p s he
    have hcr:0≤charge r s:=by rcases charge_range r s with h|h <;> omega
    rw [hc]
    by_cases hz:d=0
    · have hhr:headCode d q r=0:=by
        have h:=hd hz
        simp [headCode,charge,hz,h,ab]
      rw [hhr]
      by_cases hw:e=0
      · have hhs:headCode e p s=0:=by
          have h:=he hw
          simp [headCode,charge,hw,h,ab]
        have hcs:charge r s=1:=by rw [←hd hz,←he hw]; exact hc
        rw [hhs,hz,hw,hcs]
        simp [ab]
      · have hb:=head_le_mag_sub_one e p s hw
        rw [hz]
        unfold ab at ⊢ hb hn hm
        omega
    · have hb:=head_le_mag_sub_one d q r hz
      by_cases hw:e=0
      · have hhs:headCode e p s=0:=by
          have h:=he hw
          simp [headCode,charge,hw,h,ab]
        rw [hhs,hw]
        unfold ab at ⊢ hb hn hm
        omega
      · have hdiff:sg d≠sg e:=by
          intro hh
          exact hqp ((hq hz).trans (hh.trans (hp hw).symm))
        have hsep:ab (d-e)=ab d+ab e:=by
          by_cases h1:0<d <;> by_cases h2:0<e <;>
            simp [sg,h1,h2,ab] at hdiff ⊢ <;> omega
        have hb':=head_le_mag_sub_one e p s hw
        rw [hsep]
        change max (headCode d q r-headCode e p s) (-(headCode d q r-headCode e p s))+1≤ab d+ab e+charge r s
        omega
end HLHalf.ForwardState
