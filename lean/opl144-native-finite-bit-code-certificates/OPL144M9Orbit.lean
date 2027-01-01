import OPL144Code

namespace OPL144

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def m9 : Nat := 9
def p9 : Nat := 529

def mul9 : Nat → Nat → Nat := mulCode m9 p9

def sqIter9 : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => sqIter9 k (mul9 a a)

def fixed8Codes : List Nat :=
  (List.range 512).filter (fun a => sqIter9 3 a == a)

def f8Codes : List Nat := [0,1,28,29,332,333,336,337]

def orbit9 : List Nat :=
  (List.range 9).flatMap fun k =>
    (f8Codes.filter (fun s => s != 0)).flatMap fun s =>
      f8Codes.map fun f => Nat.xor (mul9 s (sqIter9 k 2)) f

-- Finite bit-code assertions only. Native field and orbit transport are
-- separate semantic obligations; this does not yet exclude representations.
theorem irreducible_check9 : irreducibleCheck m9 p9 = true := by decide

theorem fixed8_codes_exact : fixed8Codes = f8Codes := by decide

theorem orbit9_size : orbit9.length = 504 := by decide

-- Separate finite bits: every generated orbit code lies outside the fixed
-- set, and every outside code in the 512-code universe is generated.
theorem orbit9_avoids_fixed :
    orbit9.all (fun a => !(f8Codes.contains a)) = true := by decide

-- This checks coverage without asserting a generic field transport theorem.
def orbitCoversOutside9 : Bool :=
  (List.range 512).all fun a =>
    if f8Codes.contains a then true else orbit9.contains a

theorem orbit9_covers_outside : orbitCoversOutside9 = true := by
  decide

end OPL144
