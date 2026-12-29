import LovaszDenseStubs
import LovaszDenseWordSemantics

namespace LovaszMin.DenseColour
open LovaszDenseWitness
open scoped BigOperators

abbrev PatternIndex:=Fin 3→Fin 3
def pattern (p:PatternIndex) (j:Fin 3) : Fin 4→I :=
  if p j=0 then LovaszDenseCycleTypes.patternA (ringColour j)
  else if p j=1 then LovaszDenseCycleTypes.patternB (ringColour j)
  else LovaszDenseCycleTypes.patternC (ringColour j)

def stubs (p:PatternIndex) (central:Option I) (i:I):List V :=
  (List.finRange 13).filter (fun v=>decide (stub (pattern p) central i v))

def rootsAt (p:PatternIndex) (central:Option I) (i:I):List V :=
  if central=some i then [centralLabel] else (stubs p central i).filter (· != centralLabel)

def rootChoices (p:PatternIndex) (central:Option I):List (I→V) :=
  (rootsAt p central 0).flatMap fun a=>
  (rootsAt p central 1).flatMap fun b=>
  (rootsAt p central 2).flatMap fun c=>
  (rootsAt p central 3).map fun d=>![a,b,c,d]

def cycleEdges (p:PatternIndex):List Edge :=
  (List.finRange 3).flatMap fun j=>(List.finRange 4).map fun k=>
    ⟨ringLabel j k,ringLabel j (k+1),pattern p j k⟩

def remainingStubs (p:PatternIndex) (central:Option I) (roots:I→V) (i:I) : List V :=
  (stubs p central i).erase (roots i)

def pairsAt (p:PatternIndex) (central:Option I) (roots:I→V) (i:I):List (List Edge) :=
  (pairings (remainingStubs p central roots i)).map fun l=>l.map fun e=>⟨e.1,e.2,i⟩

def edgeKey (e:Edge):V×V :=
  if e.left<e.right then (e.left,e.right) else (e.right,e.left)

def rowGood (edges:List Edge) : Bool :=
  decide (edges.length=18) && (edges.map edgeKey).Nodup

structure Row where
  roots:I→V
  edges:List Edge

def edgeAt (row:Row) (i:EdgeId):Edge :=
  row.edges[i.val]?.getD ⟨0,0,0⟩

def rowsForRoots (p:PatternIndex) (central:Option I) (r:I→V):List Row :=
  ((pairsAt p central r 0).flatMap fun a=>
  (pairsAt p central r 1).flatMap fun b=>
  (pairsAt p central r 2).flatMap fun c=>
  (pairsAt p central r 3).map fun d=>cycleEdges p ++ a++b++c++d).filterMap fun l=>
    if rowGood l then some ⟨r,l⟩ else none

def rows (p:PatternIndex) (central:Option I):List Row :=
  (rootChoices p central).flatMap (rowsForRoots p central)

theorem mem_stubs (p:PatternIndex) (central:Option I) (i:I) (x:V):
    x∈stubs p central i↔stub (pattern p) central i x:=by simp [stubs]

theorem stubs_nodup (p:PatternIndex) (central:Option I) (i:I):(stubs p central i).Nodup :=
  (finRange_nodup 13).filter _

theorem mem_remaining_stubs (p:PatternIndex) (central:Option I) (r:I→V) (i:I) (x:V):
    x∈remainingStubs p central r i↔stub (pattern p) central i x∧x≠r i:=by
  rw [remainingStubs,List.Nodup.mem_erase_iff (stubs_nodup _ _ _),mem_stubs,and_comm]

theorem root_choices_complete (p:PatternIndex) (central:Option I) (r:I→V)
    (h:∀i,r i∈rootsAt p central i):r∈rootChoices p central := by
  unfold rootChoices
  apply List.mem_flatMap.mpr
  refine ⟨r 0,h 0,List.mem_flatMap.mpr ⟨r 1,h 1,List.mem_flatMap.mpr ⟨r 2,h 2,List.mem_map.mpr ⟨r 3,h 3,?_⟩⟩⟩⟩
  funext i
  fin_cases i <;> rfl

theorem pattern_length (p:PatternIndex) : (cycleEdges p).length=12 := by
  simp [cycleEdges,List.length_flatMap]

/-- Existing native pairing generator consumes exactly the remaining
stubs: its flattened endpoints permute the supplied list, in particular
its length charges two distinct stubs per pair. -/
theorem pairings_endpoints {n:Nat} (l:List (Fin n)) (q:List (Fin n×Fin n))
    (h:q∈pairings l):
    (q.flatMap fun e=>[e.1,e.2]).Perm l := by
  cases hlt:l with
  | nil =>
    rw [hlt] at h
    simp [pairings] at h
    subst q
    simp
  | cons a t =>
    rw [hlt,pairings] at h
    obtain ⟨b,_,he⟩:=List.mem_flatMap.mp h
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    have hh:=pairings_endpoints (t.erase b.val) p hp
    simp only [List.flatMap_cons,List.cons_append,List.nil_append]
    exact (((hh.cons b.val).trans (List.perm_cons_erase b.property).symm).cons a)
termination_by l.length
decreasing_by
  simp [hlt]
  exact List.length_erase_le (l:=t) (a:=b.val)

theorem pairings_length {n:Nat} (l:List (Fin n)) (q:List (Fin n×Fin n))
    (h:q∈pairings l):2*q.length=l.length:=by
  have he:∀q:List (Fin n×Fin n),(q.flatMap fun e=>[e.1,e.2]).length=2*q.length:=by
    intro q
    induction q with
    | nil=>rfl
    | cons a t ih=>simp [ih]; omega
  exact (he q).symm.trans (pairings_endpoints l q h).length_eq

theorem pairings_member_endpoints {n:Nat} {l:List (Fin n)} {q:List (Fin n×Fin n)}
    (h:q∈pairings l) {a b:Fin n} (he:(a,b)∈q):a∈l∧b∈l:=by
  have hp:=pairings_endpoints l q h
  exact ⟨hp.mem_iff.mp (List.mem_flatMap.mpr ⟨(a,b),he,by simp⟩),
    hp.mem_iff.mp (List.mem_flatMap.mpr ⟨(a,b),he,by simp⟩)⟩

/-- Tiny exact parameter census (27 cycle patterns and five central
choices), not a search over whole graphs. Counts raw stubs before roots. -/
theorem stub_length_total : ∀ (p:PatternIndex) (c:Option I),
  (stubs p c 0).length+(stubs p c 1).length+(stubs p c 2).length+(stubs p c 3).length=
    if c.isSome then 15 else 16 := by decide

theorem edgeKey_eq {a b:Edge} (h:edgeKey a=edgeKey b):
    a.left=b.left∧a.right=b.right ∨ a.left=b.right∧a.right=b.left := by
  unfold edgeKey at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

theorem edgeKey_of_sym {a b:Edge} (h:a.left=b.left∧a.right=b.right ∨ a.left=b.right∧a.right=b.left):
    edgeKey a=edgeKey b := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · simp [edgeKey,h1,h2]
  · simp only [edgeKey,h1,h2]
    rcases lt_trichotomy b.left b.right with h|h|h
    · simp [h,not_lt_of_gt h]
    · simp [h]
    · simp [h,not_lt_of_gt h]

#print axioms root_choices_complete
#print axioms pairings_endpoints
#print axioms pairings_length
#print axioms stub_length_total
#print axioms edgeKey_eq
end LovaszMin.DenseColour
