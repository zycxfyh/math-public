/-
The Seventh Light. Standalone expository companion, Lean 4.35.0, Init only.

Vertices are the four bits of 0..15 with the lowest bit first. A colour is
a predicate on these vertices. Any three lit corners of a rectangle force
the fourth. Two such colours covering a board exactly are unique up to
exchange, on the 18 explicit boards below. Each has two concrete integer
hyperplane witnesses with a nonempty common part.

The symmetry count, the census of the boards and the interactive hint
algorithm are separate finite computations outside this file.
-/
import Init

namespace SeventhLight

def sameSum (a b c d : Nat) : Bool :=
  [0, 1, 2, 3].all fun i =>
    (a >>> i) % 2 + (b >>> i) % 2 == (c >>> i) % 2 + (d >>> i) % 2

def Closed (P : Nat → Prop) : Prop :=
  ∀ a b c d : Nat, d < 16 → a < 16 → b < 16 → c < 16 →
    sameSum a b c d → P a → P b → P c → P d

-- For a linear form, equality of input diagonal sums implies equality
-- of output diagonal sums. This cancellation step does not require a field.
theorem closedOfSums {α : Type} [Add α] (f : Nat → α) (level : α)
    (cancel : ∀ a b c : α, a + b = a + c → b = c)
    (linear : ∀ a b c d : Nat, d < 16 → a < 16 → b < 16 → c < 16 →
      sameSum a b c d → f a + f b = f c + f d) :
    Closed (fun i => f i = level) := by
  intro a b c d hd ha hb hc diagonal x y z
  have eq := linear a b c d hd ha hb hc diagonal
  rw [x, y, z] at eq
  exact cancel level _ _ eq.symm

-- Marks P m n specifies both the required and the forbidden bits below n.
def Marks (P : Nat → Prop) (m : Nat) : Nat → Prop
  | 0 => True
  | n+1 => Marks P m n ∧ (if (m >>> n) % 2 == 1 then P n else ¬P n)

def Unique (s a b : Nat) : Prop :=
  ∀ P Q : Nat → Prop, Closed P → Closed Q → Marks (fun i => P i ∨ Q i) s 16 →
    Marks P a 16 ∧ Marks Q b 16 ∨ Marks P b 16 ∧ Marks Q a 16

structure Plane where
  a : Int
  b : Int
  c : Int
  d : Int
  level : Int

def bit (i k : Nat) : Int := Int.ofNat ((i >>> k) % 2)

def realizes (e : Plane) (m : Nat) : Bool :=
  (e.a != 0 || e.b != 0 || e.c != 0 || e.d != 0) &&
  (List.range 16).all fun i =>
    let t := e.a * bit i 0 + e.b * bit i 1 + e.c * bit i 2 + e.d * bit i 3
    (t == e.level) == ((m >>> i) % 2 == 1)

def Certified (s a b : Nat) : Prop :=
  Unique s a b ∧ ∃ u v : Plane,
    ((a ||| b == s) && (a &&& b != 0) && (a != s) && (b != s) &&
      realizes u a && realizes v b) = true

-- The macro supplies only instances of the two hypotheses. Checking the
-- change of goal, each diagonal, and the final propositional argument
-- belongs to the kernel. No native_decide or external solver is used.
-- Bits where the third vertex differs from each endpoint of the opposite
-- diagonal must be disjoint. The xor locates the fourth vertex.
open Lean in
macro "resolve_lights " s:num leftMask:num rightMask:num : tactic => do
  let (target,a,b) := (s.getNat,leftMask.getNat,rightMask.getNat)
  let vertices := (List.range 16).filter (fun i => target.testBit i)
  let some start := vertices.find? (fun i => a.testBit i && !b.testBit i)
    | Macro.throwError "the first colour needs a private vertex"
  let pivot := Syntax.mkNumLit (toString start)
  let mut union ← `(term| True)
  let mut pa ← `(term| True)
  let mut qa ← `(term| True)
  let mut pb ← `(term| True)
  let mut qb ← `(term| True)
  for i in List.range 16 do
    let j := Syntax.mkNumLit (toString i)
    let mark (yes : Bool) (x y : Term) : MacroM Term := do
      if yes then `(term| $x ∧ $y) else `(term| $x ∧ ¬$y)
    union ← mark (target.testBit i) union (← `(term| P $j ∨ Q $j))
    pa ← mark (a.testBit i) pa (← `(term| P $j))
    qa ← mark (a.testBit i) qa (← `(term| Q $j))
    pb ← mark (b.testBit i) pb (← `(term| P $j))
    qb ← mark (b.testBit i) qb (← `(term| Q $j))
  let mut rules := #[]
  for i in vertices do
    for j in vertices do
      if i >= j then continue
      for k in vertices do
        if k == i || k == j || (i ^^^ k) &&& (j ^^^ k) != 0 then continue
        let x := Syntax.mkNumLit (toString i)
        let y := Syntax.mkNumLit (toString j)
        let z := Syntax.mkNumLit (toString k)
        let d := Syntax.mkNumLit (toString (i ^^^ j ^^^ k))
        rules := rules.push (← `(tactic| have := hp $x $y $z $d (by decide) (by decide) (by decide) (by decide) (by decide)))
        rules := rules.push (← `(tactic| have := hq $x $y $z $d (by decide) (by decide) (by decide) (by decide) (by decide)))
  `(tactic| (
    intro P Q hp hq hu
    change $union at hu
    change $pa ∧ $qb ∨ $pb ∧ $qa
    $[$rules:tactic]*
    clear hp hq
    by_cases h : P $pivot
    · left
      grind (splits := 50) only
    · right
      grind (splits := 50) only))

set_option maxHeartbeats 3000000

theorem board_0357 : Certified 0x0357 0x0055 0x0303 := by
  refine ⟨?_, ⟨-1, 0, 0, -1, 0⟩, ⟨0, -1, -1, 0, 0⟩, by decide⟩
  resolve_lights 0x0357 0x0055 0x0303

theorem board_035b : Certified 0x035b 0x005a 0x0303 := by
  refine ⟨?_, ⟨-1, 0, -1, -2, -1⟩, ⟨0, -1, -1, 0, 0⟩, by decide⟩
  resolve_lights 0x035b 0x005a 0x0303

theorem board_035e : Certified 0x035e 0x005a 0x030c := by
  refine ⟨?_, ⟨-1, 0, -1, -2, -1⟩, ⟨0, -1, -2, -1, -1⟩, by decide⟩
  resolve_lights 0x035e 0x005a 0x030c

theorem board_036e : Certified 0x036e 0x0066 0x030c := by
  refine ⟨?_, ⟨-1, -1, 0, -2, -1⟩, ⟨0, -1, -2, -1, -1⟩, by decide⟩
  resolve_lights 0x036e 0x0066 0x030c

theorem board_03d5 : Certified 0x03d5 0x0055 0x03c0 := by
  refine ⟨?_, ⟨-1, 0, 0, -1, 0⟩, ⟨0, -2, 1, -1, -1⟩, by decide⟩
  resolve_lights 0x03d5 0x0055 0x03c0

theorem board_03d9 : Certified 0x03d9 0x0099 0x03c0 := by
  refine ⟨?_, ⟨-1, 1, 0, -2, 0⟩, ⟨0, -2, 1, -1, -1⟩, by decide⟩
  resolve_lights 0x03d9 0x0099 0x03c0

theorem board_0673 : Certified 0x0673 0x0033 0x0660 := by
  refine ⟨?_, ⟨0, -1, 0, -1, 0⟩, ⟨-2, -2, -1, -1, -3⟩, by decide⟩
  resolve_lights 0x0673 0x0033 0x0660

theorem board_067a : Certified 0x067a 0x005a 0x0660 := by
  refine ⟨?_, ⟨-1, 0, -1, -2, -1⟩, ⟨-2, -2, -1, -1, -3⟩, by decide⟩
  resolve_lights 0x067a 0x005a 0x0660

theorem board_166f : Certified 0x166f 0x000f 0x1668 := by
  refine ⟨?_, ⟨0, 0, -1, -1, 0⟩, ⟨-1, -1, -1, -1, -2⟩, by decide⟩
  resolve_lights 0x166f 0x000f 0x1668

theorem board_169f : Certified 0x169f 0x0099 0x1616 := by
  refine ⟨?_, ⟨-1, 1, 0, -2, 0⟩, ⟨-1, -1, -1, 0, -1⟩, by decide⟩
  resolve_lights 0x169f 0x0099 0x1616

theorem board_16be : Certified 0x16be 0x00aa 0x1616 := by
  refine ⟨?_, ⟨-1, 0, 0, 1, -1⟩, ⟨-1, -1, -1, 0, -1⟩, by decide⟩
  resolve_lights 0x16be 0x00aa 0x1616

theorem board_16eb : Certified 0x16eb 0x00c3 0x1668 := by
  refine ⟨?_, ⟨0, -1, 1, -2, 0⟩, ⟨-1, -1, -1, -1, -2⟩, by decide⟩
  resolve_lights 0x16eb 0x00c3 0x1668

theorem board_179e : Certified 0x179e 0x1188 0x1616 := by
  refine ⟨?_, ⟨-2, 1, 0, -1, -1⟩, ⟨-1, -1, -1, 0, -1⟩, by decide⟩
  resolve_lights 0x179e 0x1188 0x1616

theorem board_19f6 : Certified 0x19f6 0x0990 0x1166 := by
  refine ⟨?_, ⟨-2, 2, -1, -1, -1⟩, ⟨-1, -1, 0, -1, -1⟩, by decide⟩
  resolve_lights 0x19f6 0x0990 0x1166

theorem board_1be5 : Certified 0x1be5 0x0aa5 0x1144 := by
  refine ⟨?_, ⟨-1, 0, 1, 1, 0⟩, ⟨-2, -1, 0, -1, -1⟩, by decide⟩
  resolve_lights 0x1be5 0x0aa5 0x1144

theorem board_1be7 : Certified 0x1be7 0x0aa5 0x1166 := by
  refine ⟨?_, ⟨-1, 0, 1, 1, 0⟩, ⟨-1, -1, 0, -1, -1⟩, by decide⟩
  resolve_lights 0x1be7 0x0aa5 0x1166

theorem board_1eeb : Certified 0x1eeb 0x0cc3 0x1668 := by
  refine ⟨?_, ⟨0, -1, 1, 1, 0⟩, ⟨-1, -1, -1, -1, -2⟩, by decide⟩
  resolve_lights 0x1eeb 0x0cc3 0x1668

theorem board_3dda : Certified 0x3dda 0x055a 0x3cc0 := by
  refine ⟨?_, ⟨-1, 0, -1, -1, -1⟩, ⟨0, -1, -1, -1, -2⟩, by decide⟩
  resolve_lights 0x3dda 0x055a 0x3cc0

end SeventhLight
