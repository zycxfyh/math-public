import HLHalfReverseCode

/- UNCOMPILED candidate. Global aligned decoded distance in the original
   sum-difference coordinates, using no asymptotics or graph lift. -/
namespace HLHalf.ReverseMetric
open HLHalf HLHalf.ReverseWalk HLHalf.ReverseCode

theorem row_nonneg (xs ys:List Coded):0≤rowDist xs ys := by
  induction xs generalizing ys with
  | nil => simp [rowDist]
  | cons x xs ih =>
    cases ys with
    | nil => simp [rowDist]
    | cons y ys =>
      have h:=ih ys
      have h1:=ab_nonneg (x.1-y.1)
      have h2:=ab_nonneg (x.2-y.2)
      change 0≤ab (x.1-y.1)+ab (x.2-y.2)+rowDist xs ys
      omega

theorem row_self (xs:List Coded):rowDist xs xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ab (x.1-x.1)+ab (x.2-x.2)+rowDist xs xs=0
    simp [ab,ih]

theorem row_zero_eq (xs ys:List Coded)(hl:xs.length=ys.length)(h:rowDist xs ys=0):xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hlen:xs.length=ys.length:=by simpa using hl
      have ha:=ab_nonneg (x.1-y.1)
      have hb:=ab_nonneg (x.2-y.2)
      have hc:=row_nonneg xs ys
      change ab (x.1-y.1)+ab (x.2-y.2)+rowDist xs ys=0 at h
      have hz:rowDist xs ys=0:=by omega
      have hp:x=y:=by
        apply Prod.ext <;> unfold ab at h <;> omega
      rw [hp,ih ys hlen hz]

theorem min_budget (a b c d:Int):ab (min a c-min b d)≤ab (a-b)+ab (c-d) := by
  unfold ab
  omega

theorem level_dist (a b:Int)(xs ys:List Coded)(h:xs.length=ys.length):
    ab (level a xs-level b ys)≤ab (a-b)+rowDist xs ys := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => change ab (a-b)≤ab (a-b)+0; omega
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases x with ⟨s,c⟩
      rcases y with ⟨t,d⟩
      have hl:xs.length=ys.length:=by simpa using h
      have h1:=ih (a:=c) (b:=d) ys hl
      have h2:=min_budget a b (level c xs) (level d ys)
      have h3:=ab_nonneg (s-t)
      change ab (min a (level c xs)-min b (level d ys))≤
        ab (a-b)+(ab (s-t)+ab (c-d)+rowDist xs ys)
      omega

theorem delta_scalar (a b c d s t:Int):
    ab (2*(c-a)+parity s-(2*(d-b)+parity t))≤
      2*ab (c-d)+2*ab (a-b)+ab (s-t) := by
  have hp:=parity_distance s t
  unfold ab at *
  omega

theorem delta_dist (a b:Int)(xs ys:List Coded)(h:xs.length=ys.length):
    rowDist (delta a xs) (delta b ys)≤4*rowDist xs ys+2*ab (a-b) := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys with
    | nil => have hh:=ab_nonneg (a-b); change 0≤4*0+2*ab (a-b); omega
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rcases x with ⟨s,c⟩
      rcases y with ⟨t,d⟩
      have hl:xs.length=ys.length:=by simpa using h
      have h1:=ih (a:=c) (b:=d) ys hl
      have h2:=delta_scalar a b c d s t
      have h3:=ab_nonneg (s-t)
      change ab (s-t)+ab (2*(c-a)+parity s-(2*(d-b)+parity t))+
        rowDist (delta c xs) (delta d ys)≤
        4*(ab (s-t)+ab (c-d)+rowDist xs ys)+2*ab (a-b)
      omega

theorem head_dist (s t a b:Int)(xs ys:List Col):
    ab (dHead s a xs-dHead t b ys)≤
      2*ab (a-b)+2*ab (extra s xs-extra t ys)+ab (s-t) := by
  have hp:=parity_distance s t
  unfold dHead ab at *
  omega

theorem extra_dist (s t a b:Int)(xs ys:List Coded)
    (hl:((s,a)::xs).length=((t,b)::ys).length):
    ab (extra s (delta a xs)-extra t (delta b ys))≤rowDist ((s,a)::xs) ((t,b)::ys) := by
  by_cases h:(s,a)::xs=(t,b)::ys
  · have hp:=List.cons.inj h
    have h1:s=t:=congrArg Prod.fst hp.1
    have h2:a=b:=congrArg Prod.snd hp.1
    have hy:=hp.2
    subst t; subst b; subst ys
    simp [ab,row_self]
  · have hn:=row_nonneg ((s,a)::xs) ((t,b)::ys)
    have hh:rowDist ((s,a)::xs) ((t,b)::ys)≥1:=by
      by_contra h'
      have hz:rowDist ((s,a)::xs) ((t,b)::ys)=0:=by omega
      exact h (row_zero_eq _ _ hl hz)
    rcases extra_range s (delta a xs) with hp|hp <;>
      rcases extra_range t (delta b ys) with hq|hq <;> rw [hp,hq] <;>
      unfold ab <;> omega

theorem decode_reverse_distance (xs ys:List Coded)(hl:xs.length=ys.length):
    rowDist (decodeReverse xs) (decodeReverse ys)≤8*rowDist xs ys := by
  cases xs with
  | nil => cases ys with
    | nil => decide
    | cons y ys => simp at hl
  | cons x xs =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases x with ⟨s,a⟩
      rcases y with ⟨t,b⟩
      have hlen:xs.length=ys.length:=by simpa using hl
      have h1:=level_dist a b xs ys hlen
      have h2:=delta_dist a b xs ys hlen
      have h3:=head_dist s t (level a xs) (level b ys) (delta a xs) (delta b ys)
      have h4:=extra_dist s t a b xs ys hl
      have h5:=row_nonneg xs ys
      have h6:=ab_nonneg (s-t)
      have h7:=ab_nonneg (a-b)
      change ab (extra s (delta a xs)-extra t (delta b ys))≤
        ab (s-t)+ab (a-b)+rowDist xs ys at h4
      change ab (s-t)+
        ab (dHead s (level a xs) (delta a xs)-dHead t (level b ys) (delta b ys))+
        rowDist (delta a xs) (delta b ys)≤
        8*(ab (s-t)+ab (a-b)+rowDist xs ys)
      omega

theorem cols_pair_distance_le (s d t e:Int)(hx:valid (s,d))(hy:valid (t,e)):
    pairDist ((s+d)/2,(s-d)/2) ((t+e)/2,(t-e)/2)≤pairDist (s,d) (t,e) := by
  have h1:=congrArg Prod.fst (recover_col s d hx)
  have h2:=congrArg Prod.snd (recover_col s d hx)
  have h3:=congrArg Prod.fst (recover_col t e hy)
  have h4:=congrArg Prod.snd (recover_col t e hy)
  simp only [Prod.fst,Prod.snd] at h1 h2 h3 h4
  unfold pairDist
  simp only [Prod.fst,Prod.snd]
  rw [abs_pair]
  rw [show (s+d)/2-(t+e)/2+((s-d)/2-(t-e)/2)=s-t by omega]
  rw [show (s+d)/2-(t+e)/2-((s-d)/2-(t-e)/2)=d-e by omega]
  have ha:=ab_nonneg (s-t); have hb:=ab_nonneg (d-e)
  omega

theorem cols_rows_dist_le (xs ys:List Col)(hl:xs.length=ys.length)
    (hx:allValid xs)(hy:allValid ys):
    rowDist (colsToRows xs) (colsToRows ys)≤rowDist xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => decide
    | cons y ys => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rcases x with ⟨s,d⟩
      rcases y with ⟨t,e⟩
      have hl':xs.length=ys.length:=by simpa using hl
      have hx':allValid xs:=fun z hz=>hx z (by simp [hz])
      have hy':allValid ys:=fun z hz=>hy z (by simp [hz])
      have h1:=ih ys hl' hx' hy'
      have h2:=cols_pair_distance_le s d t e (hx _ (by simp)) (hy _ (by simp))
      change pairDist ((s+d)/2,(s-d)/2) ((t+e)/2,(t-e)/2)+
        rowDist (colsToRows xs) (colsToRows ys)≤pairDist (s,d) (t,e)+rowDist xs ys
      omega
end HLHalf.ReverseMetric
