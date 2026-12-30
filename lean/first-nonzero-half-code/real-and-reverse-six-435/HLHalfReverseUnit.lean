import HLHalfReverseMetric

/- UNCOMPILED; sharpen the already accepted reverse decoder on unit output
   edges. SumUp and CodeUp increase exactly one coordinate by one. -/
namespace HLHalf.ReverseUnit
open HLHalf HLHalf.ReverseWalk HLHalf.ReverseCode HLHalf.ReverseMetric

inductive SumUp : List Coded→List Coded→Prop
  | head (s e:Int)(xs:List Coded):SumUp ((s,e)::xs) ((s+1,e)::xs)
  | tail (x:Coded) {xs ys:List Coded}:SumUp xs ys→SumUp (x::xs) (x::ys)
inductive CodeUp : List Coded→List Coded→Prop
  | head (s e:Int)(xs:List Coded):CodeUp ((s,e)::xs) ((s,e+1)::xs)
  | tail (x:Coded) {xs ys:List Coded}:CodeUp xs ys→CodeUp (x::xs) (x::ys)

theorem sum_up_length {xs ys:List Coded}(h:SumUp xs ys):xs.length=ys.length:=by
  induction h <;> simp_all
theorem code_up_length {xs ys:List Coded}(h:CodeUp xs ys):xs.length=ys.length:=by
  induction h <;> simp_all

theorem ab_self_diff (a:Int):ab (a-a)=0:=by simp [ab]
theorem ab_succ_diff (a:Int):ab (a-(a+1))=1:=by unfold ab;omega
theorem sum_up_dist {xs ys:List Coded}(h:SumUp xs ys):rowDist xs ys=1:=by
  induction h with
  | head s e xs=>
    change ab (s-(s+1))+ab (e-e)+rowDist xs xs=1
    rw [ab_succ_diff,ab_self_diff,row_self];omega
  | @tail x xs ys h ih=>
    change ab (x.1-x.1)+ab (x.2-x.2)+rowDist xs ys=1
    rw [ab_self_diff,ab_self_diff,ih];omega
theorem code_up_dist {xs ys:List Coded}(h:CodeUp xs ys):rowDist xs ys=1:=by
  induction h with
  | head s e xs=>
    change ab (s-s)+ab (e-(e+1))+rowDist xs xs=1
    rw [ab_self_diff,ab_succ_diff,row_self];omega
  | @tail x xs ys h ih=>
    change ab (x.1-x.1)+ab (x.2-x.2)+rowDist xs ys=1
    rw [ab_self_diff,ab_self_diff,ih];omega

theorem sum_up_level {xs ys:List Coded}(h:SumUp xs ys)(a:Int):
    level a xs=level a ys:=by
  induction h generalizing a with
  | head s e xs=>rfl
  | @tail x xs ys h ih=>
    change min a (level x.2 xs)=min a (level x.2 ys)
    rw [ih]
theorem level_anchor_inc (a:Int)(xs:List Coded):
    level a xs≤level (a+1) xs ∧ level (a+1) xs≤level a xs+1:=by
  cases xs with
  | nil => change a≤a+1 ∧ a+1≤a+1;omega
  | cons x xs =>
    change min a (level x.2 xs)≤min (a+1) (level x.2 xs) ∧
      min (a+1) (level x.2 xs)≤min a (level x.2 xs)+1
    omega
theorem level_anchor_raise (a:Int)(xs:List Coded)(h:level a xs<level (a+1) xs):
    level a xs=a:=by
  cases xs with
  | nil=>rfl
  | cons x xs=>
    change min a (level x.2 xs)<min (a+1) (level x.2 xs) at h
    change min a (level x.2 xs)=a
    omega
theorem code_up_level {xs ys:List Coded}(h:CodeUp xs ys)(a:Int):
    level a xs≤level a ys ∧ level a ys≤level a xs+1:=by
  induction h generalizing a with
  | head s e xs=>
    have hh:=level_anchor_inc e xs
    change min a (level e xs)≤min a (level (e+1) xs) ∧
      min a (level (e+1) xs)≤min a (level e xs)+1
    omega
  | @tail x xs ys h ih=>
    have hh:=ih x.2
    change min a (level x.2 xs)≤min a (level x.2 ys) ∧
      min a (level x.2 ys)≤min a (level x.2 xs)+1
    omega

-- Critical improvement: a strict rise of the minimum in a noninitial unit
-- change cannot change the first nonzero tail sign from positive to negative.
theorem code_up_strict_first {xs ys:List Coded}(h:CodeUp xs ys)(a:Int)
    (hlt:level a xs<level a ys)(hs:firstSign (delta a ys)=false):
    firstSign (delta a xs)=false:=by
  induction h generalizing a with
  | head s e xs =>
    change min a (level e xs)<min a (level (e+1) xs) at hlt
    have hl:level e xs<level (e+1) xs:=by omega
    have hm:=level_anchor_raise e xs hl
    have he:e<a:=by omega
    have hp:=parity_range s
    have hneg:2*(e-a)+parity s<0:=by omega
    have hn:2*(e-a)+parity s≠0:=by omega
    have hsg:sg (2*(e-a)+parity s)=false:=by simp [sg];omega
    simp [delta,firstSign,hn,hsg]
  | @tail x xs ys h ih =>
    rcases x with ⟨s,e⟩
    change min a (level e xs)<min a (level e ys) at hlt
    have hh:level e xs<level e ys:=by omega
    by_cases hz:2*(e-a)+parity s=0
    · have hsign:firstSign (delta e ys)=false:=by simpa [delta,firstSign,hz] using hs
      simpa [delta,firstSign,hz] using ih e hh hsign
    · have hsign:sg (2*(e-a)+parity s)=false:=by simpa [delta,firstSign,hz] using hs
      simp [delta,firstSign,hz,hsign]

theorem extra_bounds (s:Int)(xs:List Col):0≤extra s xs ∧ extra s xs≤1:=by
  rcases extra_range s xs with h|h <;> omega
theorem extra_diff_one (s t:Int)(xs ys:List Col):ab (extra s xs-extra t ys)≤1:=by
  have h1:=extra_bounds s xs
  have h2:=extra_bounds t ys
  unfold ab
  omega
theorem code_up_extra {xs ys:List Coded}(h:CodeUp xs ys)(a s:Int)
    (hlt:level a xs<level a ys):extra s (delta a ys)≤extra s (delta a xs):=by
  by_cases hp:parity s=0
  · by_cases hy:firstSign (delta a ys)=false
    · have hx:=code_up_strict_first h a hlt hy
      simp [extra,hp,hy,hx]
    · have hn:0≤extra s (delta a xs):=(extra_bounds _ _).1
      simpa [extra,hp,hy] using hn
  · simp [extra,hp]

theorem code_up_head_budget {xs ys:List Coded}(h:CodeUp xs ys)(a s:Int):
    ab (dHead s (level a xs) (delta a xs)-dHead s (level a ys) (delta a ys))≤2:=by
  have hm:=code_up_level h a
  have h1:=extra_bounds s (delta a xs)
  have h2:=extra_bounds s (delta a ys)
  by_cases hlt:level a xs<level a ys
  · have he:=code_up_extra h a s hlt
    unfold dHead ab
    omega
  · unfold dHead ab
    omega

theorem sum_up_decode {xs ys:List Coded}(h:SumUp xs ys):
    rowDist (decodeReverse xs) (decodeReverse ys)≤6:=by
  cases h with
  | head s e xs=>
    have h1:=head_dist s (s+1) (level e xs) (level e xs) (delta e xs) (delta e xs)
    rw [ab_self_diff,ab_succ_diff] at h1
    have h2:=extra_diff_one s (s+1) (delta e xs) (delta e xs)
    change ab (s-(s+1))+ab (dHead s (level e xs) (delta e xs)-
      dHead (s+1) (level e xs) (delta e xs))+rowDist (delta e xs) (delta e xs)≤6
    rw [ab_succ_diff,row_self]
    omega
  | @tail x xs ys h =>
    rcases x with ⟨s,e⟩
    have h1:=delta_dist e e xs ys (sum_up_length h)
    rw [sum_up_dist h,ab_self_diff] at h1
    have hm:=sum_up_level h e
    have h2:=head_dist s s (level e xs) (level e ys) (delta e xs) (delta e ys)
    rw [hm,ab_self_diff,ab_self_diff] at h2
    have h3:=extra_diff_one s s (delta e xs) (delta e ys)
    change ab (s-s)+ab (dHead s (level e xs) (delta e xs)-
      dHead s (level e ys) (delta e ys))+rowDist (delta e xs) (delta e ys)≤6
    rw [hm,ab_self_diff]
    omega

theorem code_up_decode {xs ys:List Coded}(h:CodeUp xs ys):
    rowDist (decodeReverse xs) (decodeReverse ys)≤6:=by
  cases h with
  | head s e xs=>
    have h1:=delta_dist e (e+1) xs xs rfl
    rw [row_self,ab_succ_diff] at h1
    have h2:=level_dist e (e+1) xs xs rfl
    rw [row_self,ab_succ_diff] at h2
    have h3:=head_dist s s (level e xs) (level (e+1) xs) (delta e xs) (delta (e+1) xs)
    rw [ab_self_diff] at h3
    have h4:=extra_diff_one s s (delta e xs) (delta (e+1) xs)
    change ab (s-s)+ab (dHead s (level e xs) (delta e xs)-
      dHead s (level (e+1) xs) (delta (e+1) xs))+rowDist (delta e xs) (delta (e+1) xs)≤6
    rw [ab_self_diff]
    omega
  | @tail x xs ys h =>
    rcases x with ⟨s,e⟩
    have h1:=delta_dist e e xs ys (code_up_length h)
    rw [code_up_dist h,ab_self_diff] at h1
    have h2:=code_up_head_budget h e s
    change ab (s-s)+ab (dHead s (level e xs) (delta e xs)-
      dHead s (level e ys) (delta e ys))+rowDist (delta e xs) (delta e ys)≤6
    rw [ab_self_diff]
    omega
end HLHalf.ReverseUnit
