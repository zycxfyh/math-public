import HLHalfReverseUnit

/- UNCOMPILED exact unit-path extension in the actual integer list L1 metric,
   independent of the decoder. No graph libraries or topology required. -/
namespace HLHalf.ReverseUnitPath
open HLHalf HLHalf.ReverseCode HLHalf.ReverseMetric HLHalf.ReverseUnit

def Step (xs ys:List Coded):Prop:=SumUp xs ys ∨ CodeUp xs ys
def EitherStep (xs ys:List Coded):Prop:=Step xs ys ∨ Step ys xs

theorem row_symm (xs ys:List Coded):rowDist xs ys=rowDist ys xs:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> rfl
  | cons x xs ih=>
    cases ys with
    | nil=>rfl
    | cons y ys=>
      change ab (x.1-y.1)+ab (x.2-y.2)+rowDist xs ys=
        ab (y.1-x.1)+ab (y.2-x.2)+rowDist ys xs
      rw [ih,show y.1-x.1= -(x.1-y.1) by omega,ab_neg,
        show y.2-x.2= -(x.2-y.2) by omega,ab_neg]
theorem row_triangle (xs ys zs:List Coded)(hxy:xs.length=ys.length)(hyz:ys.length=zs.length):
    rowDist xs zs≤rowDist xs ys+rowDist ys zs:=by
  induction xs generalizing ys zs with
  | nil=>cases ys <;> cases zs <;> simp_all [rowDist]
  | cons x xs ih=>
    cases ys with
    | nil=>simp at hxy
    | cons y ys=>
      cases zs with
      | nil=>simp at hyz
      | cons z zs=>
        have h1:=abs_le_add (x.1-y.1) (y.1-z.1)
        have h2:=abs_le_add (x.2-y.2) (y.2-z.2)
        rw [show x.1-y.1+(y.1-z.1)=x.1-z.1 by omega] at h1
        rw [show x.2-y.2+(y.2-z.2)=x.2-z.2 by omega] at h2
        have hh:=ih ys zs (by simpa using hxy) (by simpa using hyz)
        change ab (x.1-z.1)+ab (x.2-z.2)+rowDist xs zs≤
          (ab (x.1-y.1)+ab (x.2-y.2)+rowDist xs ys)+
          (ab (y.1-z.1)+ab (y.2-z.2)+rowDist ys zs)
        omega

theorem either_step_cons {xs ys:List Coded}(x:Coded)(h:EitherStep xs ys):
    EitherStep (x::xs) (x::ys):=by
  rcases h with (h|h)|(h|h)
  · exact Or.inl (Or.inl (SumUp.tail x h))
  · exact Or.inl (Or.inr (CodeUp.tail x h))
  · exact Or.inr (Or.inl (SumUp.tail x h))
  · exact Or.inr (Or.inr (CodeUp.tail x h))

-- Take a unit step toward the target; intermediate coordinates lie between
-- their initial and terminal integer values. Decreases are allowed.
theorem step_towards (xs ys:List Coded)(hlen:xs.length=ys.length)(hn:xs≠ys):
    ∃ zs,EitherStep xs zs ∧ zs.length=xs.length ∧
      rowDist zs ys=rowDist xs ys-1:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all
  | cons x xs ih=>
    cases ys with
    | nil=>simp at hlen
    | cons y ys=>
      rcases x with ⟨s,a⟩
      rcases y with ⟨t,b⟩
      by_cases hs:s=t
      · subst t
        by_cases ha:a=b
        · subst b
          have h0:xs≠ys:=by intro h;apply hn;rw [h]
          obtain ⟨zs,hh,hz,hd⟩:=ih ys (by simpa using hlen) h0
          refine ⟨(s,a)::zs,either_step_cons (s,a) hh,by simp [hz],?_⟩
          change ab (s-s)+ab (a-a)+rowDist zs ys=
            ab (s-s)+ab (a-a)+rowDist xs ys-1
          omega
        · by_cases hab:a<b
          · refine ⟨(s,a+1)::xs,Or.inl (Or.inr (CodeUp.head s a xs)),rfl,?_⟩
            change ab (s-s)+ab (a+1-b)+rowDist xs ys=
              ab (s-s)+ab (a-b)+rowDist xs ys-1
            unfold ab
            omega
          · have hh:CodeUp ((s,a-1)::xs) ((s,a)::xs):=by
              simpa [show a-1+1=a by omega] using CodeUp.head s (a-1) xs
            refine ⟨(s,a-1)::xs,Or.inr (Or.inr hh),rfl,?_⟩
            change ab (s-s)+ab (a-1-b)+rowDist xs ys=
              ab (s-s)+ab (a-b)+rowDist xs ys-1
            unfold ab
            omega
      · by_cases hst:s<t
        · refine ⟨(s+1,a)::xs,Or.inl (Or.inl (SumUp.head s a xs)),rfl,?_⟩
          change ab (s+1-t)+ab (a-b)+rowDist xs ys=
            ab (s-t)+ab (a-b)+rowDist xs ys-1
          unfold ab
          omega
        · have hh:SumUp ((s-1,a)::xs) ((s,a)::xs):=by
            simpa [show s-1+1=s by omega] using SumUp.head (s-1) a xs
          refine ⟨(s-1,a)::xs,Or.inr (Or.inl hh),rfl,?_⟩
          change ab (s-1-t)+ab (a-b)+rowDist xs ys=
            ab (s-t)+ab (a-b)+rowDist xs ys-1
          unfold ab
          omega

theorem either_unit_decode {xs ys:List Coded}(h:EitherStep xs ys):
    rowDist (decodeReverse xs) (decodeReverse ys)≤6:=by
  rcases h with (h|h)|(h|h)
  · exact sum_up_decode h
  · exact code_up_decode h
  · rw [row_symm];exact sum_up_decode h
  · rw [row_symm];exact code_up_decode h

theorem from_unit_bound (m:Nat):
    ∀ xs ys:List Coded,xs.length=ys.length→(rowDist xs ys).toNat=m→
      rowDist (decodeReverse xs) (decodeReverse ys)≤6*rowDist xs ys:=by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro xs ys hlen hm
    by_cases heq:xs=ys
    · subst ys;rw [row_self,row_self];omega
    · obtain ⟨zs,hstep,hzlen,hd⟩:=step_towards xs ys hlen heq
      have hn:=row_nonneg xs ys
      have hzn:=row_nonneg zs ys
      have hlt:(rowDist zs ys).toNat<m:=by omega
      have hh:=ih (rowDist zs ys).toNat hlt zs ys (hzlen.trans hlen) rfl
      have hu:=either_unit_decode hstep
      have htr:=row_triangle (decodeReverse xs) (decodeReverse zs) (decodeReverse ys)
        (by simpa [decode_reverse_length] using hzlen.symm)
        (by simpa [decode_reverse_length] using hzlen.trans hlen)
      omega

theorem decode_reverse_distance_six (xs ys:List Coded)(hlen:xs.length=ys.length):
    rowDist (decodeReverse xs) (decodeReverse ys)≤6*rowDist xs ys:=
  from_unit_bound (rowDist xs ys).toNat xs ys hlen rfl
end HLHalf.ReverseUnitPath
