/- STATIC UNCOMPILED candidate for small F2 matrix-space orbit counts.
   This file checks numerical matrix-code facts and starts a native matrix
   semantics bridge. It is not yet the original R-module classification.
   The mathematical completeness proof and marking/stabilizer argument
   are in PROOF.md. No native_decide or external oracle. -/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Basic

set_option autoImplicit false
namespace P029.SplitThree

def bit (h i : Nat) : Nat := if h.testBit i then 1 else 0

def vectorOfCode (n h : Nat) : Fin n → ZMod 2 := fun i =>
    if h.testBit i.val then 1 else 0

def matrixOfCode (m n h : Nat) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => if h.testBit (i.val * n + j.val) then 1 else 0

def component (u h x i : Nat) : Nat :=
  ((List.range u).foldl (fun acc j => acc + bit h (i*u+j) * bit x j) 0) % 2

def actCode (u w h x : Nat) : Nat :=
  (List.range w).foldl (fun acc i => acc + 2^i * component u h x i) 0

def mulEntry (k n A B i j : Nat) : Nat :=
  ((List.range k).foldl (fun acc z =>
    acc + bit A (i*k+z) * bit B (z*n+j)) 0) % 2

def mulCode (m k n A B : Nat) : Nat :=
  (List.range m).foldl (fun acc i =>
    (List.range n).foldl (fun a j => a + 2^(i*n+j) * mulEntry k n A B i j) acc) 0

def nzVectors (u : Nat) : List Nat := (List.range (2^u)).drop 1

def isGL (u a : Nat) : Bool :=
  (nzVectors u).all (fun x => actCode u u a x != 0)

def gl (u : Nat) : List Nat :=
  (List.range (2^(u*u))).filter (isGL u)

def span3 (a b c : Nat) : List Nat :=
  [0,a,b,c,Nat.xor a b,Nat.xor a c,Nat.xor b c,Nat.xor (Nat.xor a b) c]

def lineImage (u h v : Nat) : Bool :=
  ((List.range (2^u)).all (fun x =>
      actCode u 2 h x == 0 || actCode u 2 h x == v)) &&
    ((List.range (2^u)).any (fun x => actCode u 2 h x == v))

def coverage (u : Nat) (s : List Nat) : Bool :=
  [1,2,3].all (fun v => s.any (fun h => lineImage u h v))

def commonKernelZero (u : Nat) (s : List Nat) : Bool :=
  (nzVectors u).all (fun x => s.any (fun h => actCode u 2 h x != 0))

def good (u : Nat) (a b c : Nat) : Bool :=
  coverage u (span3 a b c) && commonKernelZero u (span3 a b c)

def ellAction (u P Q h : Nat) : Nat :=
  mulCode 2 2 u Q (mulCode 2 u u h P)

def sameSet (s t : List Nat) : Bool :=
  s.all t.contains && t.all s.contains

def stabilizerCount (u a b c : Nat) : Nat :=
  ((gl u).flatMap (fun P => (gl 2).filter (fun Q =>
    sameSet (span3 a b c)
      (span3 (ellAction u P Q a) (ellAction u P Q b) (ellAction u P Q c))))).length

-- Concrete native bridge on both relevant rectangle sizes; no trusted
-- encoding cast. Full arbitrary matrix composition and module bridge remain.
theorem act22 : ∀ (h : Fin 16) (x : Fin 4) (i : Fin 2),
    (matrixOfCode 2 2 h.val).mulVec (vectorOfCode 2 x.val) i =
      vectorOfCode 2 (actCode 2 2 h.val x.val) i := by decide +kernel

theorem act23 : ∀ (h : Fin 64) (x : Fin 8) (i : Fin 2),
    (matrixOfCode 2 3 h.val).mulVec (vectorOfCode 3 x.val) i =
      vectorOfCode 2 (actCode 3 2 h.val x.val) i := by decide +kernel

theorem gl2_count : (gl 2).length = 6 := by decide +kernel
theorem gl3_count : (gl 3).length = 168 := by decide +kernel

theorem normal22_rank1 : good 2 1 2 8 = true := by decide +kernel
theorem normal22_rank2 : good 2 9 2 4 = true := by decide +kernel
theorem normal32_independent : good 3 1 16 36 = true := by decide +kernel
theorem normal32_dependent : good 3 1 8 34 = true := by decide +kernel

theorem stab22_rank1 : stabilizerCount 2 1 2 8 = 4 := by decide +kernel
theorem stab22_rank2 : stabilizerCount 2 9 2 4 = 6 := by decide +kernel
theorem stab32_independent : stabilizerCount 3 1 16 36 = 6 := by decide +kernel
theorem stab32_dependent : stabilizerCount 3 1 8 34 = 24 := by decide +kernel

-- Genuine rejected complete-space examples: each violates only one condition.
theorem commonKernel_control : coverage 3 (span3 1 2 8) = true ∧
    commonKernelZero 3 (span3 1 2 8) = false := by decide +kernel

theorem missingLine_control : commonKernelZero 3 (span3 1 16 4) = true ∧
    coverage 3 (span3 1 16 4) = false := by decide +kernel

-- Numerical orbit-stabilizer consequence IF the original algebraic
-- classification/marking bridge is implemented, not itself an IMM theorem.
theorem countArithmetic : 2 + (168 / 4 : Nat) + 168 / 6 + 168 / 6 + 168 / 24 = 107 := by decide +kernel

#print axioms act22
#print axioms act23
#print axioms stab22_rank1
#print axioms stab22_rank2
#print axioms stab32_independent
#print axioms stab32_dependent
#print axioms commonKernel_control
#print axioms missingLine_control
#print axioms countArithmetic
end P029.SplitThree

