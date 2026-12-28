import MatchUpper
namespace MatchingCount

structure Raw where
  sig : Nat
  d : Nat
  w1 : Nat
  w2 : Nat
  choices : List Nat
deriving Inhabited

def rawDefault : Raw := ⟨0,0,0,0,[]⟩

def decodeKey (m : Nat) (hm : 0<m) (x : Nat) : Key m :=
  ⟨x%(2*m),Nat.mod_lt _ (by omega)⟩

def decodeOrder (m : Nat) (hm : 0<m) (c : Nat) : List (Key m) :=
  (List.range (2*m)).map fun i => decodeKey m hm (c/(2*m)^i)

def directed (m : Nat) : List (Constraint m) :=
  (allKeys m).flatMap fun a => ((allKeys m).filter fun b => a != b).map fun b => (a,b)

def unordered (m : Nat) : List (Constraint m) :=
  (allKeys m).flatMap fun a => ((allKeys m).filter fun b => decide (a < b)).map fun b => (a,b)

def decodeState (m : Nat) (s : Nat) : State m :=
  ((directed m).zipIdx).filterMap fun ci => if s.testBit ci.2 then some ci.1 else none

def decodeChoice (m : Nat) (hm : 0<m) (c : Nat) : Choice m :=
  if c = 0 then .known else
    let x := c-1
    let y := x/2
    .ref (x%2 == 1) (y/(2*m)^(2*m)) (decodeOrder m hm (y%(2*m)^(2*m)))

def decodeRow (m : Nat) (hm : 0<m) (r : Raw) : Row m :=
  ⟨decodeState m r.sig,r.d,decodeOrder m hm r.w1,decodeOrder m hm r.w2,
    ((unordered m).zip r.choices).map fun p => (p.1,decodeChoice m hm p.2)⟩
end MatchingCount

