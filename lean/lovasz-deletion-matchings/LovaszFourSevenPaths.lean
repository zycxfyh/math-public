import Lean
import Mathlib.Data.Fin.Basic

/- Finite normalized *path* core for the seven-vertex Lovasz t=4
structural argument, not a graph enumeration and not a completed
original-statement proof. The old SMT/CNF is not imported.

Fix one near-perfect matching M0 on the six remaining vertices,
with its three pairs labelled (0,1),(2,3),(4,5). At a chosen high
root the other three deletion matchings use three distinct forced
first neighbors. Up to the symmetry of three pairs, their seed sets
are {0,2,4} or {0,1,2}. An alternating path after its first M0 pair
can visit at most two additional different M0 pairs.

The candidate proves only the finite path-family lemma conditional
on the explicit hypotheses below. The original matching-to-path,
forced-neighbor, and no-alternating-cycle bridges still require
independent Lean verification. -/

namespace LovaszMin.FourSevenPaths

abbrev Vertex := Fin 6
abbrev Edge := Vertex × Vertex
def vertices : List Vertex := List.finRange 6
def indices : List (Fin 3) := List.finRange 3

/-- Fixed three matching pairs, no arbitrary vertex ordering
assumption: the separate bridge must produce this labeling. -/
def mate (v : Vertex) : Vertex :=
  if v = 0 then 1 else if v = 1 then 0 else
  if v = 2 then 3 else if v = 3 then 2 else
  if v = 4 then 5 else 4

def pairIndex (v : Vertex) : Nat := v.val / 2

def edge (u v : Vertex) : Edge := if u ≤ v then (u,v) else (v,u)

theorem mate_involutive : ∀ v : Vertex, mate (mate v) = v := by decide +kernel
theorem mate_ne : ∀ v : Vertex, mate v ≠ v := by decide +kernel
theorem mate_same_pair : ∀ v : Vertex, pairIndex (mate v) = pairIndex v := by decide +kernel
theorem pair_eq_iff : ∀ u v : Vertex, pairIndex u = pairIndex v ↔ u = v ∨ u = mate v := by decide +kernel
theorem edge_symm : ∀ u v : Vertex, edge u v = edge v u := by decide +kernel

set_option maxHeartbeats 800000 in
theorem edge_eq_iff : ∀ u v a b : Vertex,
    edge u v = edge a b ↔ (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by decide +kernel

/-- false = 1+1+1 seed distribution, true = 2+1+0. -/
def seed (shape : Bool) (i : Fin 3) : Vertex :=
  if shape then
    if i=0 then 0 else if i=1 then 1 else 2
  else
    if i=0 then 0 else if i=1 then 2 else 4

def start (shape : Bool) (i : Fin 3) : Vertex := mate (seed shape i)

inductive Tail
  | stop
  | one (x : Vertex)
  | two (x y : Vertex)
  deriving DecidableEq, BEq, Repr

def tailVertices : Tail → List Vertex
  | .stop => []
  | .one x => [x]
  | .two x y => [x,y]

def finish (s : Vertex) : Tail → Vertex
  | .stop => s
  | .one x => x
  | .two _ y => y

/-- An even endpoint x is reached from previous even endpoint s by
the nonmatching edge s--mate(x), followed by the fixed matching pair.
Only these extra nonmatching edges are counted here. -/
def pathEdges (s : Vertex) : Tail → List Edge
  | .stop => []
  | .one x => [edge s (mate x)]
  | .two x y => [edge s (mate x), edge x (mate y)]

def allowed (s : Vertex) : List Vertex :=
  vertices.filter (fun x => decide (pairIndex x ≠ pairIndex s))

/-- All simple alternating tails starting after a specified seed,
on at most three distinct M0 pairs. There are exactly 13 per seed.
These are path shapes, not graphs or perfect-matchings enumeration. -/
def allTails (s : Vertex) : List Tail :=
  [.stop] ++ ((allowed s).map Tail.one) ++
  ((allowed s).flatMap fun x =>
    ((allowed s).filter fun y => decide (pairIndex y ≠ pairIndex x)).map (Tail.two x))

theorem allTails_stop : ∀ s : Vertex, Tail.stop ∈ allTails s := by
  intro s; simp [allTails]
theorem allTails_one : ∀ s x : Vertex,
    Tail.one x ∈ allTails s ↔ pairIndex x ≠ pairIndex s := by
  intro s x; simp [allTails,allowed,vertices,List.mem_flatMap]
theorem allTails_two : ∀ s x y : Vertex,
    Tail.two x y ∈ allTails s ↔
      pairIndex x ≠ pairIndex s ∧ pairIndex y ≠ pairIndex s ∧ pairIndex y ≠ pairIndex x := by
  intro s x y; simp [allTails,allowed,vertices,List.mem_flatMap,and_assoc,and_comm]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩=>⟨b,a,c⟩⟩

theorem allTails_count : ∀ s : Vertex, (allTails s).length = 13 := by decide +kernel

/-- A chosen deletion path cannot visit another seed's initial even
endpoint later: the direct seed prefix could replace its prefix
and change the forced first root edge. -/
def noLaterStart (shape : Bool) (t : Tail) : Bool :=
  (tailVertices t).all fun v => indices.all fun i => v != start shape i

def restrictedTails (shape : Bool) (i : Fin 3) : List Tail :=
  (allTails (start shape i)).filter (noLaterStart shape)

theorem restricted_mem_iff (shape : Bool) (i : Fin 3) (t : Tail) :
    t ∈ restrictedTails shape i ↔
      t ∈ allTails (start shape i) ∧ noLaterStart shape t = true := by
  exact List.mem_filter

theorem one_each_counts :
    (restrictedTails false 0).length = 5 ∧
    (restrictedTails false 1).length = 5 ∧
    (restrictedTails false 2).length = 5 := by decide +kernel

theorem two_one_zero_counts :
    (restrictedTails true 0).length = 8 ∧
    (restrictedTails true 1).length = 8 ∧
    (restrictedTails true 2).length = 3 := by decide +kernel

structure Family where
  t0 : Tail
  t1 : Tail
  t2 : Tail
  deriving DecidableEq, Repr

def Family.tail (P : Family) (i : Fin 3) : Tail :=
  if i = 0 then P.t0 else if i = 1 then P.t1 else P.t2

def target (shape : Bool) (P : Family) (i : Fin 3) : Vertex :=
  finish (start shape i) (P.tail i)

def extraEdges (shape : Bool) (P : Family) : List Edge :=
  (indices.flatMap fun i => pathEdges (start shape i) (P.tail i)).eraseDups

def enabled (shape : Bool) (E : List Edge) (j : Fin 3) (t : Tail) : Bool :=
  (pathEdges (start shape j) t).all (fun e => E.contains e)

/-- Every legal route to target i must have seed i. At the original
high root the three corresponding first edges are forced. -/
def rightStarts (shape : Bool) (P : Family) (E : List Edge) : Bool :=
  indices.all fun i => indices.all fun j =>
    (allTails (start shape j)).all fun t =>
      !(enabled shape E j t && (finish (start shape j) t == target shape P i)) ||
        (j == i)

/-- Every extra edge must be forced by at least one deletion. It
must therefore appear in every legal path to that terminal. Since
M0 contains none of these extra edges, M0 cannot force one. -/
def forcedExtra (shape : Bool) (P : Family) (E : List Edge) : Bool :=
  E.all fun e => indices.any fun i => indices.all fun j =>
    (allTails (start shape j)).all fun t =>
      !(enabled shape E j t && (finish (start shape j) t == target shape P i)) ||
        (pathEdges (start shape j) t).contains e

/-- Alternating cycles on two or three distinct M0 pairs. Each
listed extra edge connects the even endpoint to the next mate;
a listed cycle would permit flipping M0 and contradict uniqueness. -/
def cycleCandidates : List (List Edge) :=
  (vertices.flatMap fun x =>
    (allowed x).map fun y =>
      [edge x (mate y),edge y (mate x)]) ++
  (vertices.flatMap fun x =>
    (allowed x).flatMap fun y =>
      ((allowed x).filter fun z => decide (pairIndex z ≠ pairIndex y)).map fun z =>
        [edge x (mate y),edge y (mate z),edge z (mate x)])

theorem cycle_count : cycleCandidates.length = 72 := by decide +kernel

def noCycles (E : List Edge) : Bool :=
  cycleCandidates.all fun q => !(q.all fun e => E.contains e)

def validFamily (shape : Bool) (P : Family) : Bool :=
  let E := extraEdges shape P
  decide ((indices.map (target shape P)).Nodup) &&
  rightStarts shape P E &&
  forcedExtra shape P E &&
  noCycles E

/-- Structural case proof. We examine just the 125 or 192 normalized
path families. The semantic hypotheses reject impossible families;
the conclusion is intentionally the conservative at-most-two extra
edge bound needed for the seven-vertex theorem. -/
def goodCase (shape : Bool) (P : Family) : Bool :=
  decide ((extraEdges shape P).length ≤ 2) || !(validFamily shape P)

def checkShape (shape : Bool) : Bool :=
  (restrictedTails shape 0).all fun t0 =>
    (restrictedTails shape 1).all fun t1 =>
      (restrictedTails shape 2).all fun t2 =>
        goodCase shape ⟨t0,t1,t2⟩

set_option maxHeartbeats 1500000 in
theorem normalized_111_check : checkShape false = true := by rfl

set_option maxHeartbeats 1500000 in
theorem normalized_210_check : checkShape true = true := by rfl

theorem normalized_extra_le_two (shape : Bool) (P : Family)
    (h0 : P.t0 ∈ restrictedTails shape 0)
    (h1 : P.t1 ∈ restrictedTails shape 1)
    (h2 : P.t2 ∈ restrictedTails shape 2)
    (hv : validFamily shape P = true) :
    (extraEdges shape P).length ≤ 2 := by
  have h : checkShape shape = true := by
    cases shape
    · exact normalized_111_check
    · exact normalized_210_check
  unfold checkShape at h
  have h' := List.all_eq_true.mp h P.t0 h0
  have h'' := List.all_eq_true.mp h' P.t1 h1
  have h''' := List.all_eq_true.mp h'' P.t2 h2
  have hh : decide ((extraEdges shape P).length ≤ 2) = true := by
    cases P
    simpa [goodCase,hv] using h'''
  exact of_decide_eq_true hh

/- Independent structural negative controls. A valid configuration
exists, so the condition is not vacuous. A wrongly shared target
route, a bypassed extra edge, or an alternating cycle causes a real
rejection under each named predicate. -/
def stopFamily : Family := ⟨.stop,.stop,.stop⟩
theorem control_no_extra_valid_111 : validFamily false stopFamily = true := by rfl
theorem control_no_extra_valid_210 : validFamily true stopFamily = true := by rfl

def wrongSeedFamily : Family := ⟨.one 2,.stop,.one 0⟩
theorem control_wrong_seed :
    rightStarts false wrongSeedFamily (extraEdges false wrongSeedFamily) = false := by rfl

def bypassFamily : Family := ⟨.two 2 4,.stop,.one 0⟩
theorem control_unforced_edge :
    forcedExtra false bypassFamily (extraEdges false bypassFamily) = false := by rfl

def cycleFamily : Family := ⟨.two 2 5,.stop,.one 4⟩
theorem control_cycle :
    noCycles (extraEdges true cycleFamily) = false := by rfl

#print axioms allTails_one
#print axioms allTails_two
#print axioms edge_eq_iff
#print axioms restricted_mem_iff
#print axioms normalized_extra_le_two
#print axioms control_no_extra_valid_111
#print axioms control_no_extra_valid_210
#print axioms control_wrong_seed
#print axioms control_unforced_edge
#print axioms control_cycle

end LovaszMin.FourSevenPaths
