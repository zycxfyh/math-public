import Init

namespace OPL144

-- Polynomial bit codes over F₂, least-significant bit is constant coefficient.
def combinations : List Nat → List Nat
  | [] => [0]
  | b :: bs =>
      let s := combinations bs
      s ++ s.map (Nat.xor b)

def shiftReduce (m p a : Nat) : Nat :=
  if a * 2 < 2 ^ m then a * 2 else Nat.xor (a * 2) p

def mulBits (m p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
      Nat.xor (if b % 2 = 1 then a else 0)
        (mulBits m p k (shiftReduce m p a) (b / 2))

def mulCode (m p a b : Nat) : Nat := mulBits m p m a b

-- Cancel terms from degree d+k down to d, where q is monic degree d.
def remBits (q d : Nat) : Nat → Nat → Nat
  | 0, a => if a.testBit d then Nat.xor a q else a
  | k + 1, a =>
      remBits q d k
        (if a.testBit (d + (k + 1)) then Nat.xor a (q * 2 ^ (k + 1)) else a)

def irreducibleCheck (m p : Nat) : Bool :=
  (List.range (m / 2)).all fun d0 =>
    let d := d0 + 1
    (List.range (2 ^ d)).all fun tail =>
      remBits (2 ^ d + tail) d (m - d) p != 0

def nonzeroCombinations (bs : List Nat) : List Nat :=
  (combinations bs).filter (fun a => a != 0)

def products (m p : Nat) (xs ys : List Nat) : List Nat :=
  (nonzeroCombinations xs).flatMap fun a =>
    (nonzeroCombinations ys).map (mulCode m p a)

def A : List Nat := [1,2,4,8]
def B11 : List Nat := [1,1052,1224,168]
def B13 : List Nat := [1,4809,2927,7242]

end OPL144
