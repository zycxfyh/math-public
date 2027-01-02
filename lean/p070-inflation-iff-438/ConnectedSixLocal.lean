import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

namespace ConnectedSix

def lw (b : Bool) : Nat := if b then 4 else 1
def rw (b : Bool) : Nat := if b then 6 else 3
def iw (b : Bool) : Nat := if b then 2 else 3
abbrev Roles (b : Bool) := Fin (lw b) ⊕ (Fin (rw b) ⊕ (Fin (iw b) × Fin 6))

def localMap : (b : Bool) → Roles b → Fin 22
  | true, .inl i => ![20,0,1,2] i
  | true, .inr (.inl i) => ![9,21,19,13,14,15] i
  | true, .inr (.inr (j,i)) => ![![3,4,5,8,7,6],![10,11,12,18,17,16]] j i
  | false, .inl _ => 20
  | false, .inr (.inl i) => ![9,19,21] i
  | false, .inr (.inr (j,i)) => ![![2,1,0,10,11,12],![3,4,5,8,7,6],![13,14,15,18,17,16]] j i

theorem localMap_bijective (b : Bool) : Function.Bijective (localMap b) := by
  cases b <;> unfold Function.Bijective <;> decide

noncomputable def localEquiv (b : Bool) : Roles b ≃ Fin 22 :=
  Equiv.ofBijective (localMap b) (localMap_bijective b)

/-- The first two terminal vertices, two disjoint K3,3 minus its distinguished edge,
and two attachment vertices numbered 14 and 15. -/
def ends (i : Fin 22) : Fin 16 × Fin 16 :=
  ![(0,2),(2,6),(2,7),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(1,5),
    (0,8),(8,12),(8,13),(9,11),(9,12),(9,13),(10,11),(10,12),(10,13),(1,11),
    (14,0),(15,1)] i

def Touch (a b : Fin 22) : Prop :=
  (ends a).1 = (ends b).1 ∨ (ends a).1 = (ends b).2 ∨
  (ends a).2 = (ends b).1 ∨ (ends a).2 = (ends b).2

instance : DecidableRel Touch := by unfold Touch; infer_instance

theorem local_noloop : ∀ i, (ends i).1 ≠ (ends i).2 := by decide

theorem local_simple : ∀ i j : Fin 22,
  ((ends i = ends j) ∨ ((ends i).1 = (ends j).2 ∧ (ends i).2 = (ends j).1)) → i=j := by
  decide

theorem inside_chain (b : Bool) : ∀ (j : Fin (iw b)) (k : Fin 5),
  Touch (localMap b (.inr (.inr (j,k.castSucc))))
    (localMap b (.inr (.inr (j,k.succ)))) := by
  cases b <;> decide

theorem marked_left_chain : ∀ (k : Fin 3),
  Touch (localMap true (.inl k.castSucc)) (localMap true (.inl k.succ)) := by decide

theorem marked_right_chain : ∀ (k : Fin 5),
  Touch (localMap true (.inr (.inl k.castSucc)))
    (localMap true (.inr (.inl k.succ))) := by decide

theorem unmarked_right_chain : ∀ (k : Fin 2),
  Touch (localMap false (.inr (.inl k.castSucc)))
    (localMap false (.inr (.inl k.succ))) := by decide

-- Corrupted local table intentionally duplicates a genuine edge: reject bijectivity.
example : ¬ Function.Bijective (fun (i : Fin 22) => if i=1 then (0 : Fin 22) else i) := by decide
-- Two disjoint local edges do not establish connection.
example : ¬ Touch 1 16 := by decide

-- #print axioms localMap_bijective
-- #print axioms local_simple
-- #print axioms inside_chain
end ConnectedSix
