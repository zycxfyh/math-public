import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/- Exact finite scalar certificate for F3 literal rank-five pointwise upper candidate.
   UNCOMPILED; this file checks finite arithmetic only, not original algebra theorem.
   All polynomials stored as low-to-high coefficient lists. -/
namespace P036F3PointwiseCert

abbrev F := ZMod 3
abbrev P := List F

def add : P → P → P
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: add xs ys

def neg (a : P) : P := a.map Neg.neg

def sub (a b : P) : P := add a (neg b)

def mul : P → P → P
  | [], _ => []
  | x :: xs, ys => add (ys.map (fun y => x * y)) (0 :: mul xs ys)

def norm : P → P
  | [] => []
  | x :: xs =>
    let ys := norm xs
    if ys.isEmpty && x == 0 then [] else x :: ys

def eqP (a b : P) : Bool := norm a == norm b

def comp : P → P → P
  | [], _ => []
  | a :: as, x => add [a] (mul x (comp as x))

def negVarAux : Bool → P → P
  | _, [] => []
  | b, x :: xs => (if b then -x else x) :: negVarAux (!b) xs

def negVar (a : P) : P := negVarAux false a

abbrev Pair := P × P

def pairAdd (u v : Pair) : Pair := (add u.1 v.1, add u.2 v.2)

def pairMul (δ : F) (u v : Pair) : Pair :=
  (add (mul u.1 v.1) (mul (mul u.2 (negVar v.2)) [δ, 0, 2]),
   add (mul u.1 v.2) (mul u.2 (negVar v.1)))

def pairComp (δ : F) : P → Pair → Pair
  | [], _ => ([], [])
  | c :: cs, b => pairAdd ([c], []) (pairMul δ b (pairComp δ cs b))

def Ppoly (p0 p1 : F) : P := [p0, p1, 1]

def h0 (p0 p1 : F) : P :=
  mul (comp (Ppoly p0 p1) [1,1,2])
      (mul [0,1] (mul [2,1] (mul [1,1] [1,1])))

def h1 (p0 p1 : F) : P :=
  mul (comp (Ppoly p0 p1) [2,1,1])
      (mul [2,1] (mul [1,1] (mul [1,1] [1,1])))

def bpoly : P := [0,2,1,1]

def fpoly (p0 p1 : F) : P :=
  mul (comp (Ppoly p0 p1) [p1,2])
      (sub [1] (mul [p1,2] [p1,2]))

def tpoly (p0 p1 : F) : P := mul (Ppoly p0 p1) [1,0,2]

def BP (p0 p1 : F) : Pair := ([p0, p1, 2], [0,1])
-- -p1/2 = p1 in F3.

structure Row where
  p0 : F
  p1 : F
  H : P
  U : P
  V : P
  Q : P
  Qdiv : P
  K : P
  raw0 : P
  raw1 : P
  Kdiv0 : P
  Kdiv1 : P
  R : P
  Rdiv : P
  L : P
  LdivR : P
  deriving DecidableEq

def good (r : Row) : Bool :=
  let k := pairComp (r.p1 * r.p1 - r.p0) r.K (BP r.p0 r.p1)
  eqP (add (mul r.U (h0 r.p0 r.p1)) (mul r.V (h1 r.p0 r.p1))) r.H &&
  eqP (comp r.Q bpoly) (mul r.H r.Qdiv) &&
  eqP k.1 r.raw0 && eqP k.2 r.raw1 &&
  eqP r.raw0 (mul (fpoly r.p0 r.p1) r.Kdiv0) &&
  eqP r.raw1 (mul (fpoly r.p0 r.p1) r.Kdiv1) &&
  eqP (comp r.R [0,0,1]) (mul (tpoly r.p0 r.p1) r.Rdiv) &&
  eqP r.L (mul r.K r.Q) &&
  eqP r.L (mul r.R r.LdivR) &&
  (List.getLast? r.L == some 1) && decide (r.L.length ≤ 10)

def mutateK (r : Row) : Row :=
  { r with K := add r.K [1] }

def rows : List Row := [
  { p0 := 0, p1 := 0, H := [2,2,1,1], U := [0,0,1,0,1], V := [1,1,1,2,2], Q := [2,1], Qdiv := [1],
    K := [0,0,2,1], raw0 := [0,0,0,0,1,0,2], raw1 := [0,0,0,2,0,1], Kdiv0 := [0,0,1], Kdiv1 := [0,2],
    R := [0,2,1], Rdiv := [2], L := [0,0,1,1,1], LdivR := [0,2,1] },
  { p0 := 1, p1 := 0, H := [2,2,1,1], U := [2,0,1,0,1], V := [2,1,1,2,2], Q := [2,1], Qdiv := [1],
    K := [1,2,2,2,1], raw0 := [2,0,1,0,2,0,2,0,2], raw1 := [0,1,0,2,0,2,0,1], Kdiv0 := [2,0,1,0,1], Kdiv1 := [0,1,0,2],
    R := [2,0,1], Rdiv := [2], L := [2,2,0,0,1,1], LdivR := [1,1,1,1] },
  { p0 := 2, p1 := 0, H := [0,1,2,2,2,2,2,1], U := [1], V := [2], Q := [0,1,1,1], Qdiv := [2,1,1],
    K := [1,2,0,2,1], raw0 := [1,0,2,0,1,0,0,0,2], raw1 := [0,1,0,2,0,2,0,1], Kdiv0 := [2,0,2,0,1], Kdiv1 := [0,2,0,2],
    R := [1,1,1], Rdiv := [2], L := [0,1,0,0,1,0,0,1], LdivR := [0,1,2,0,2,1] },
  { p0 := 0, p1 := 1, H := [0,2,0,1,2,0,1], U := [1,1], V := [1,2], Q := [0,1,1,1], Qdiv := [1,1,0,1],
    K := [0,1,1,1], raw0 := [0,1,2,1,2,1,2], raw1 := [0,1,0,1,0,1], Kdiv0 := [1,1,1], Kdiv1 := [1,2],
    R := [0,1,1,1], Rdiv := [0,1,2], L := [0,0,1,2,0,2,1], LdivR := [0,1,1,1] },
  { p0 := 1, p1 := 1, H := [2,1,2,1,2,1], U := [2,1,1], V := [1,1,2], Q := [2,0,0,1], Qdiv := [1,1,0,1,1],
    K := [2,0,2,1,0,1], raw0 := [0,0,0,2,2,1,0,2,2,1,2], raw1 := [0,0,0,2,0,1,0,2,0,1], Kdiv0 := [1,0,2,1,0,1,1], Kdiv1 := [1,2,0,0,1,2],
    R := [2,0,0,1], Rdiv := [2,1,2], L := [1,0,1,1,0,1,1,0,1], LdivR := [2,0,2,1,0,1] },
  { p0 := 2, p1 := 1, H := [2,2,1,1], U := [1,2,1,1,2], V := [2,0,0,0,1], Q := [2,1], Qdiv := [1],
    K := [1,2,0,0,2,1], raw0 := [0,2,2,0,1,0,2,0,2,1,2], raw1 := [0,2,0,0,0,0,0,0,0,1], Kdiv0 := [1,0,2,2,2,1,1], Kdiv1 := [1,2,0,0,1,2],
    R := [2,1,2,1], Rdiv := [1,1,2], L := [2,2,2,0,1,1,1], LdivR := [1,2,2,1] },
  { p0 := 0, p1 := 2, H := [1,0,1,0,1], U := [0,2], V := [1,1], Q := [1,1,1], Qdiv := [1,2,1],
    K := [0,1,1,1], raw0 := [0,2,2,2,2,2,2], raw1 := [0,1,0,1,0,1], Kdiv0 := [1,2,1], Kdiv1 := [2,2],
    R := [0,1,1,1], Rdiv := [0,2,2], L := [0,1,2,0,2,1], LdivR := [1,1,1] },
  { p0 := 1, p1 := 2, H := [0,2,2,1,0,2,1,1], U := [1], V := [2], Q := [0,2,0,0,1], Qdiv := [2,2,1,0,0,1],
    K := [2,0,2,1,0,1], raw0 := [0,0,0,1,2,2,0,1,2,2,2], raw1 := [0,0,0,2,0,1,0,2,0,1], Kdiv0 := [1,0,2,2,0,2,1], Kdiv1 := [2,2,0,0,2,2],
    R := [2,0,0,1], Rdiv := [2,2,2], L := [0,1,0,1,1,0,1,1,0,1], LdivR := [0,2,0,2,1,0,1] },
  { p0 := 2, p1 := 2, H := [2,2,1,1], U := [1,1,2,2,2], V := [1,0,2,2,1], Q := [2,1], Qdiv := [1],
    K := [1,2,0,0,2,1], raw0 := [0,1,2,0,1,0,2,0,2,2,2], raw1 := [0,2,0,0,0,0,0,0,0,1], Kdiv0 := [1,0,2,1,2,2,1], Kdiv1 := [2,2,0,0,2,2],
    R := [2,1,2,1], Rdiv := [1,2,2], L := [2,2,2,0,1,1,1], LdivR := [1,2,2,1] }
]

def rowFor (p0 p1 : F) : Row :=
  rows.getD (3 * p1.val + p0.val)
    { p0 := 0, p1 := 0, H := [], U := [], V := [], Q := [], Qdiv := [],
      K := [], raw0 := [], raw1 := [], Kdiv0 := [], Kdiv1 := [],
      R := [], Rdiv := [], L := [], LdivR := [] }

theorem rowFor_indices (p0 p1 : F) :
    (rowFor p0 p1).p0 = p0 ∧ (rowFor p0 p1).p1 = p1 := by
  fin_cases p0 <;> fin_cases p1 <;> constructor <;> rfl

theorem rowFor_good (p0 p1 : F) : good (rowFor p0 p1) = true := by
  fin_cases p0 <;> fin_cases p1 <;> decide

theorem rowFor_negative (p0 p1 : F) :
    good (mutateK (rowFor p0 p1)) = false := by
  fin_cases p0 <;> fin_cases p1 <;> decide

end P036F3PointwiseCert
