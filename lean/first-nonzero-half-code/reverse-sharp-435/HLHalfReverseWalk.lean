import HLOrbitFiber

/- UNCOMPILED candidate: exact anchored differences with a minimum-level
   normalization, using only the existing sum-difference representation. -/
namespace HLHalf.ReverseWalk
open HLHalf HLHalf.Fiber

def stride (x : Col) : Int := (x.2-parity x.1)/2
def walk : Int → List Col → List Coded
  | _, [] => []
  | a, x::xs => let b:=a+stride x; (x.1,b)::walk b xs
def delta : Int → List Coded → List Col
  | _, [] => []
  | a, x::xs => (x.1,2*(x.2-a)+parity x.1)::delta x.2 xs
def level : Int → List Coded → Int
  | a, [] => a
  | a, x::xs => min a (level x.2 xs)
def shiftCodes (c : Int) (xs : List Coded) : List Coded :=
  xs.map fun x=>(x.1,x.2+c)
def anchor (m : Int) (xs : List Col) : Int := m-level 0 (walk 0 xs)

theorem delta_valid (a : Int) (xs : List Coded) : allValid (delta a xs) := by
  induction xs generalizing a with
  | nil => simp [delta,allValid]
  | cons x xs ih =>
    rcases x with ⟨s,e⟩
    intro y hy
    simp only [delta,List.mem_cons] at hy
    rcases hy with rfl|hy
    · simp [valid,parity] <;> omega
    · exact ih e y hy

theorem stride_delta (s a b:Int):stride (s,2*(b-a)+parity s)=b-a := by
  change (2*(b-a)+parity s-parity s)/2=b-a
  omega

theorem walk_delta (a:Int)(xs:List Coded):walk a (delta a xs)=xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,b⟩
    simp only [delta,walk,stride_delta,Prod.fst,Prod.snd]
    rw [show a+(b-a)=b by omega,ih]

theorem stride_mul (x:Col)(h:valid x):2*stride x+parity x.1=x.2 := by
  rcases x with ⟨s,d⟩
  simp [valid,parity] at h
  unfold stride parity
  omega

theorem delta_walk (a:Int)(xs:List Col)(h:allValid xs):delta a (walk a xs)=xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have hx:valid x:=h x (by simp)
    have ht:allValid xs:=fun z hz=>h z (by simp [hz])
    rcases x with ⟨s,d⟩
    have hh:=stride_mul (s,d) hx
    simp only [walk,delta,Prod.fst,Prod.snd]
    rw [show a+stride (s,d)-a=stride (s,d) by omega]
    rw [hh,ih _ ht]

theorem walk_length (a:Int)(xs:List Col):(walk a xs).length=xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [walk,ih]

theorem delta_length (a:Int)(xs:List Coded):(delta a xs).length=xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [delta,ih]

theorem walk_fst (a:Int)(xs:List Col):(walk a xs).map Prod.fst=xs.map Prod.fst := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [walk,ih]

theorem delta_fst (a:Int)(xs:List Coded):(delta a xs).map Prod.fst=xs.map Prod.fst := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [delta,ih]

theorem walk_shift (a c:Int)(xs:List Col):
    walk (a+c) xs=shiftCodes c (walk a xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change (x.1,a+c+stride x)::walk (a+c+stride x) xs=
      (x.1,a+stride x+c)::shiftCodes c (walk (a+stride x) xs)
    rw [show a+c+stride x=a+stride x+c by omega,ih]

theorem level_shift (a c:Int)(xs:List Coded):
    level (a+c) (shiftCodes c xs)=level a xs+c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change min (a+c) (level (x.2+c) (shiftCodes c xs))=
      min a (level x.2 xs)+c
    rw [ih]
    omega

theorem level_walk (a:Int)(xs:List Col):
    level a (walk a xs)=level 0 (walk 0 xs)+a := by
  have hw:walk a xs=shiftCodes a (walk 0 xs):=by
    simpa using walk_shift 0 a xs
  rw [hw]
  simpa using level_shift 0 a (walk 0 xs)

theorem level_anchor (m:Int)(xs:List Col):
    level (anchor m xs) (walk (anchor m xs) xs)=m := by
  rw [level_walk]
  unfold anchor
  omega

theorem anchor_delta (a:Int)(xs:List Coded):
    anchor (level a xs) (delta a xs)=a := by
  have hh:=level_walk a (delta a xs)
  rw [walk_delta] at hh
  unfold anchor
  omega

theorem level_le_head (a:Int)(xs:List Coded):level a xs≤a := by
  cases xs with
  | nil => simp [level]
  | cons x xs => change min a (level x.2 xs)≤a; omega

theorem level_le_member (a:Int)(xs:List Coded)(x:Coded)(hx:x∈xs):
    level a xs≤x.2 := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|hh
    · have h:=level_le_head x.2 ys
      change min a (level x.2 ys)≤x.2; omega
    · have h:=ih y.2 hh
      change min a (level y.2 ys)≤x.2; omega

theorem level_nonneg (a:Int)(xs:List Coded)(ha:0≤a)(h:allCode xs):
    0≤level a xs := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    have hx:0≤x.2:=h x (by simp)
    have ht:allCode xs:=fun z hz=>h z (by simp [hz])
    have hh:=ih x.2 hx ht
    change 0≤min a (level x.2 xs); omega

theorem anchor_nonneg (m:Int)(xs:List Col)(hm:0≤m):0≤anchor m xs := by
  have h:=level_le_head 0 (walk 0 xs)
  unfold anchor
  omega

theorem walk_anchor_valid (m:Int)(xs:List Col)(hm:0≤m):
    allCode (walk (anchor m xs) xs) := by
  intro x hx
  have h:=level_le_member (anchor m xs) (walk (anchor m xs) xs) x hx
  rw [level_anchor] at h
  change 0≤x.2
  omega
end HLHalf.ReverseWalk
