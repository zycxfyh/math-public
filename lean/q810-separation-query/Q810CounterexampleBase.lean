import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Q810 original C1 counterexample: shared frozen finite interface.
Shared frozen definitions, with explicit computable adjacency and arc enumeration.
No theorem scope is changed. -/

namespace Q810.Counterexample
open Finset SimpleGraph
open scoped BigOperators

abbrev BaseV := Fin 17

def baseEdges : Finset (BaseV × BaseV) :=
  {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,0),
   (8,9),(9,10),(10,11),(11,12),(12,13),(13,14),(14,15),(15,8),
   (1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15),(0,16),(8,16)}

def base : SimpleGraph BaseV :=
  SimpleGraph.fromRel (fun x y => (x,y) ∈ baseEdges)

instance : DecidableRel base.Adj := by
  unfold base
  infer_instance

abbrev Arc := {p : BaseV × BaseV // base.Adj p.1 p.2}

def children (a : Arc) : Finset Arc :=
  Finset.univ.filter (fun b => b.val.2 = a.val.1 ∧ b.val.1 ≠ a.val.2)

def prevWeight : ℕ → ℕ
  | 0 => 77 | 1 => 98 | 2 => 101 | 3 => 102
  | 4 => 101 | 5 => 98 | 6 => 93 | _ => 86

def nextWeight : ℕ → ℕ
  | 0 => 77 | 1 => 86 | 2 => 93 | 3 => 98
  | 4 => 101 | 5 => 102 | 6 => 101 | _ => 98

def rungWeight : ℕ → ℕ
  | 0 => 100 | 1 => 91 | 2 => 96 | 3 => 99
  | 4 => 100 | 5 => 99 | 6 => 96 | _ => 91

def twiceA (a : Arc) : ℕ :=
  let x := a.val.1.val
  let y := a.val.2.val
  let i := x % 8
  if x = 16 then 52
  else if y = ((i+7)%8)+(x/8)*8 then prevWeight i
  else if y = ((i+1)%8)+(x/8)*8 then nextWeight i
  else rungWeight i

def cavityA (a : Arc) : ℚ := (twiceA a : ℚ)/2

def rootTreeMean (x : BaseV) : ℚ :=
  1 + (1/2 : ℚ) * ((Finset.univ : Finset Arc).filter
    (fun a => a.val.2=x)).sum cavityA

def R : ℕ := 1122
def girthBound : ℕ := 4492

/-- Finite actual base and typed cavity table. -/
def BaseTableGoal : Prop :=
  Fintype.card BaseV = 17 ∧ baseEdges.card = 25 ∧
  (∀ a : Arc, 26 ≤ cavityA a ∧ cavityA a ≤ 51 ∧
      (children a).card ≤ 2 ∧
      cavityA a = 1+(1/2:ℚ)*(children a).sum cavityA) ∧
  rootTreeMean 16 = 51

/-- Existence of a finite high-girth graph with an actual native local
neighbor bijection to the finite 17-vertex base graph. -/
structure CoverData (n : ℕ) where
  G : SimpleGraph (Fin n)
  typ : Fin n → BaseV
  root : Fin n
  root_type : typ root = 16
  map_adj : ∀ {x y : Fin n}, G.Adj x y → base.Adj (typ x) (typ y)
  lift_neigh : ∀ (x : Fin n) (z : BaseV), base.Adj (typ x) z →
    ∃! y : Fin n, G.Adj x y ∧ typ y=z
  highGirth : ∀ (x : Fin n) (p : G.Walk x x), p.IsCycle → girthBound < p.length

def CoverExistenceGoal : Prop := ∃ n : ℕ, Nonempty (CoverData n)

/-- Typed finite nonbacktracking path tree: words give successive base
vertices after the origin; root is the empty word. -/
noncomputable def nodes : ℕ → Arc → Finset (List BaseV)
  | 0,_ => {[]}
  | h+1,a => insert [] ((children a).biUnion
      (fun b => (nodes h b).image (List.cons b.val.1)))

def validPath (a : Arc) (p : List BaseV) : Prop :=
  let q := a.val.2 :: a.val.1 :: p
  (∀ k x y, q[k]? = some x → q[k+1]? = some y → base.Adj x y) ∧
  (∀ k x z, q[k]? = some x → q[k+2]? = some z → x ≠ z)

def openPath (S : Finset (List BaseV)) (p : List BaseV) : Prop :=
  ∀ k ∈ Finset.range (p.length+1), 0<k → p.take k ∈ S

noncomputable def cluster (h : ℕ) (a : Arc) (S : Finset (List BaseV)) :
    Finset (List BaseV) := by
  classical
  exact (nodes h a).filter (openPath S)

def avoidsFrontier (h : ℕ) (a : Arc) (S : Finset (List BaseV)) : Prop :=
  ∀ p ∈ cluster h a S, p.length < h

noncomputable def avg {X : Type*} [DecidableEq X] (U : Finset X)
    (f : Finset X → ℚ) : ℚ :=
  (U.powerset.sum f)/(2:ℚ)^U.card

noncomputable def pathMass (h : ℕ) (a : Arc) : ℚ :=
  (nodes h a).sum (fun p => (1/2:ℚ)^p.length)

noncomputable def cleanMass (a : Arc) : ℚ := by
  classical
  exact avg ((nodes R a).erase [])
    (fun S => if avoidsFrontier R a S then ((cluster R a S).card:ℚ) else 0)

/-- Finite path combinatorics and actual conditioned retained-word average.
The last inequality includes no survival/tail hypothesis: it must be proved. -/
def CavityGoal : Prop :=
  (∀ h a p, p∈nodes h a ↔ p.length≤h ∧ validPath a p) ∧
  (∀ h a, pathMass h a≤cavityA a) ∧
  (∀ a, 25≤cleanMass a)

end Q810.Counterexample
