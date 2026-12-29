import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/- User-authorized mathematical definition only. Standalone unpublished candidate.
   No imports from private heuristic-learning checkout. No kernel run yet. -/
namespace HLHalf

abbrev Col := Int × Int  -- (sum, signed difference)
abbrev Coded := Int × Int  -- side condition: second integer is nonnegative
abbrev State := Option Bool

def ab (x : Int) : Int := max x (-x)
def sg (x : Int) : Bool := decide (0 < x)
def minusFlag (q : Bool) (d : Int) : Int := if sg d = q then 0 else 1
def parity (s : Int) : Int := s % 2
def bit (s e : Int) : Int := if parity s = parity e then 0 else 1

def valid (x : Col) : Prop := parity x.1 = parity x.2
def validCode (x : Coded) : Prop := 0 ≤ x.2
def flip (x : Col) : Col := (x.1, -x.2)
def flipState : State → State := Option.map (!·)

def signed (b : Bool) (a : Int) : Int := if b then a else -a

def encStep (q : State) (x : Col) : State × Coded :=
  if x.2 = 0 then (q, (x.1, 0))
  else
    (some (sg x.2), (x.1, match q with
      | none => ab x.2 / 2
      | some old => ab x.2 - minusFlag old x.2))

def decStep (initial : Bool) (q : State) (x : Coded) : State × Col :=
  let f := bit x.1 x.2
  let a := match q with
    | none => 2 * x.2 + parity x.1
    | some _ => x.2 + f
  let b := match q with
    | none => initial
    | some old => if f = 1 then !old else old
  if a = 0 then (q, (x.1, 0)) else (some b, (x.1, signed b a))

def run (step : State → α → State × β) : State → List α → List β
  | _, [] => []
  | q, a :: xs => (step q a).2 :: run step (step q a).1 xs

def encode (xs : List Col) : List Coded := run encStep none xs
def decode (xs : List Coded) : List Col := run (decStep true) none xs

def firstSign : List Col → Bool
  | [] => true
  | x :: xs => if x.2 = 0 then firstSign xs else sg x.2

def rowsToCols (xs : List (Int × Int)) : List Col :=
  xs.map fun x => (x.1+x.2,x.1-x.2)
def colsToRows (xs : List Col) : List (Int × Int) :=
  xs.map fun x => ((x.1+x.2)/2,(x.1-x.2)/2)

def exchanged (xs : List (Int×Int)) : List (Int×Int) :=
  xs.map fun x => (x.2,x.1)
def orbit (xs ys : List Col) : Prop := xs=ys ∨ xs=ys.map flip

def allValid (xs : List Col) : Prop := ∀ x∈xs,valid x
def allCode (xs : List Coded) : Prop := ∀ x∈xs,validCode x
def codeNat (xs : List Coded) : List (Int×Nat) :=
  xs.map fun x => (x.1,x.2.toNat)
def natCode (xs : List (Int×Nat)) : List Coded :=
  xs.map fun x => (x.1,(x.2:Int))

theorem ab_nonneg (x:Int):0≤ab x:=by
  unfold ab
  omega

theorem ab_neg (x:Int):ab (-x)=ab x:=by
  unfold ab
  omega

theorem parity_range (x:Int):0≤parity x ∧ parity x<2:=by
  unfold parity
  omega

theorem parity_ab (x:Int):parity (ab x)=parity x:=by
  unfold parity ab
  omega

theorem bit_range (s e:Int):bit s e=0 ∨ bit s e=1:=by
  unfold bit
  split_ifs <;> simp

theorem ab_signed (b:Bool)(a:Int)(ha:0≤a):ab (signed b a)=a:=by
  cases b <;> simp [signed,ab,max_def] <;> omega

theorem sign_signed (b:Bool)(a:Int)(ha:0<a):sg (signed b a)=b:=by
  cases b <;> simp [sg,signed] <;> omega

theorem signed_mag (x:Int):signed (sg x) (ab x)=x:=by
  by_cases h:0<x
  · simp [signed,sg,h]
    unfold ab
    omega
  · simp [signed,sg,h]
    unfold ab
    omega

theorem first_mag (s d:Int)(h:parity s=parity d):
    2*(ab d/2)+parity s=ab d:=by
  rw [h,← parity_ab d]
  unfold parity
  omega

theorem later_bit (s d f:Int)(h:parity s=parity d)
    (hf:f=0 ∨ f=1):bit s (ab d-f)=f:=by
  have hp:=parity_ab d
  unfold bit parity at *
  rcases hf with h0|h1 <;> subst f <;> split_ifs <;> omega

theorem decoded_later_parity (s e:Int):parity (e+bit s e)=parity s:=by
  unfold bit parity
  split_ifs <;> omega

theorem decode_first_floor (s e:Int)(he:0≤e):
    (2*e+parity s)/2=e:=by
  unfold parity
  omega

theorem row_col_parity (u v:Int):valid (u+v,u-v):=by
  unfold valid parity
  omega

theorem recover_pair (u v:Int):
    ((u+v+(u-v))/2,(u+v-(u-v))/2)=(u,v):=by
  apply Prod.ext <;> omega

theorem recover_col (s d:Int)(h:valid (s,d)):
    ((s+d)/2+(s-d)/2,(s+d)/2-(s-d)/2)=(s,d):=by
  simp [valid,parity] at h
  apply Prod.ext <;> omega

theorem nat_code_roundtrip (xs:List Coded)(h:allCode xs):
    natCode (codeNat xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have hx:0≤x.2:=h x (by simp)
    have hxs:allCode xs:=fun z hz=>h z (by simp [hz])
    change (x.1, (x.2.toNat:Int)) :: natCode (codeNat xs) = x :: xs
    rw [Int.toNat_of_nonneg hx, ih hxs]

theorem code_nat_roundtrip (xs:List (Int×Nat)):codeNat (natCode xs)=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change (x.1, (x.2:Int).toNat) :: codeNat (natCode xs) = x :: xs
    rw [Int.toNat_natCast,ih]

end HLHalf
