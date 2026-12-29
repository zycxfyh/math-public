import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

namespace LovaszDenseCycleTypes
abbrev V := Fin 4
abbrev Colour := Fin 4
def patternA (i : Colour) : V → Colour :=
  if i=1 then ![0,2,3,2] else if i=2 then ![0,1,3,1] else ![0,1,2,1]
def patternB (i : Colour) : V → Colour :=
  if i=1 then ![0,3,2,3] else if i=2 then ![0,3,1,3] else ![0,2,1,2]
def patternC (i : Colour) : V → Colour :=
  if i=1 then ![2,3,2,3] else if i=2 then ![1,3,1,3] else ![1,2,1,2]

def proper (i : Colour) (c : V → Colour) : Prop :=
  (∀ j, c j≠i) ∧ (∀ j, c j≠c (j+1)) ∧
  (Finset.univ.filter (fun j : V=>c j=0)).card≤1

instance (i : Colour) (c : V → Colour) : Decidable (proper i c) := by
  unfold proper
  infer_instance

def dihedral (r : V) (rev : Bool) (j : V) : V :=
  if rev then r-j else r+j

def isCanonical (i : Colour) (c : V → Colour) (r : V) (rev : Bool) : Prop :=
  (∀ j, c (dihedral r rev j)=patternA i j) ∨
  (∀ j, c (dihedral r rev j)=patternB i j) ∨
  (∀ j, c (dihedral r rev j)=patternC i j)

instance (i : Colour) (c : V → Colour) (r : V) (rev : Bool) :
    Decidable (isCanonical i c r rev) := by
  unfold isCanonical
  infer_instance

/-- Exact eight dihedral index maps on a four-cycle are bijections. -/
theorem dihedral_bijective : ∀ (r : V) (rev : Bool), Function.Bijective (dihedral r rev) := by
  decide

/-- Either direction of a dihedral map takes consecutive edge positions
to consecutive positions. -/
theorem dihedral_adjacent : ∀ (r j : V) (rev : Bool),
    dihedral r rev (j+1)=dihedral r rev j+1 ∨
    dihedral r rev j=dihedral r rev (j+1)+1 := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Fully finite 3-colour proper C4 patterns with at most one colour0
edge. No permutations of an entire original graph are searched. -/
theorem only_three_types :
    ∀ (i : Colour), i≠0 → ∀ (c : V→Colour), proper i c →
      ∃ (r : V) (rev : Bool), isCanonical i c r rev := by
  decide

/-- The representative patterns themselves satisfy the exact guard. -/
theorem canonical_valid : ∀ i : Colour, i≠0 →
    proper i (patternA i) ∧ proper i (patternB i) ∧ proper i (patternC i) := by
  decide

theorem alternating_zero_rejected : ¬ proper 1 (![0,2,0,2] : V→Colour) := by
  decide

#print axioms dihedral_bijective
#print axioms dihedral_adjacent
#print axioms only_three_types
#print axioms canonical_valid
#print axioms alternating_zero_rejected
end LovaszDenseCycleTypes

