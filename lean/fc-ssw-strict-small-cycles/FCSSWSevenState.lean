/- SSW7 finite certificate state. Each colour stores seven explicit
   bitset rows, not nested symbolic functions or an external search state.
   The invariant is one-way soundness: every stored arc/reach is actual.
   No assertion of completeness of reachability is used. -/
import FCSSWSevenInterval
import Init.Data.Vector.OfFn

namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven
abbrev Hue := Fin 3

structure State where
  actual : Vector (Vector (Option Hue) 7) 7
  reached : Vector (Vector Nat 7) 3

def arcAt (s : State) (a b : P7) : Option Hue :=
  (s.actual[a.val]'a.isLt)[b.val]'b.isLt

def rowAt (s : State) (k : Hue) (a : P7) : Nat :=
  (s.reached[k.val]'k.isLt)[a.val]'a.isLt

def reachAt (s : State) (k : Hue) (a b : P7) : Bool :=
  (rowAt s k a).testBit b.val

def emptyState : State :=
  ⟨Vector.ofFn (fun _ => Vector.ofFn (fun _ => none)),
   Vector.ofFn (fun _ => Vector.ofFn (fun i : P7 => 2^i.val))⟩

structure Valid (G : Digraph P7) (c : P7→P7→Hue) (s : State) : Prop where
  arc : ∀ a b k, arcAt s a b=some k → G.Adj a b ∧ c a b=k
  reach : ∀ k a b, reachAt s k a b=true → MonoIn G c k a b

theorem empty_valid (G : Digraph P7) (c : P7→P7→Hue) : Valid G c emptyState := by
  refine ⟨?_,?_⟩
  · intro a b k h
    simp [arcAt,emptyState] at h
  · intro k a b h
    have he : a.val=b.val := by
      simpa [reachAt,rowAt,emptyState,Nat.testBit_two_pow] using h
    obtain rfl := Fin.ext he
    exact Relation.ReflTransGen.refl

/-- Insertion in one colour: every prior source reaching a can also reach
    each old destination of b. Packed by whole row OR. -/
def insertReach (s : State) (k : Hue) (a b : P7) : State :=
  {s with reached := Vector.ofFn fun q =>
    if q=k then Vector.ofFn fun x =>
      if reachAt s k x a then rowAt s k x ||| rowAt s k b else rowAt s k x
    else s.reached[q.val]'q.isLt}

theorem row_insert_eq (s : State) (k q : Hue) (a b x : P7) :
    rowAt (insertReach s k a b) q x =
      if q=k then
        if reachAt s k x a then rowAt s k x ||| rowAt s k b else rowAt s k x
      else rowAt s q x := by
  by_cases h : q=k <;> simp [insertReach,rowAt,h]

theorem reach_insert_eq (s : State) (k q : Hue) (a b x y : P7) :
    reachAt (insertReach s k a b) q x y =
      if q=k then reachAt s k x y || (reachAt s k x a && reachAt s k b y)
      else reachAt s q x y := by
  change (rowAt (insertReach s k a b) q x).testBit y.val = _
  rw [row_insert_eq]
  by_cases h : q=k
  · subst q
    simp only [if_pos rfl]
    cases he : reachAt s k x a <;>
      simp [he,reachAt,Nat.testBit_or]
  · simp [h,reachAt]

/-- No completeness or transitive-closure computation correctness is
    needed. Every boolean true after insertion is justified by actual
    concatenation of unrestricted monochromatic walks. -/
theorem insert_reach_valid {G : Digraph P7} {c : P7→P7→Hue} {s : State}
    (hv : Valid G c s) {k : Hue} {a b : P7} (hnew : MonoIn G c k a b) :
    Valid G c (insertReach s k a b) := by
  refine ⟨?_,?_⟩
  · intro x y q h
    exact hv.arc x y q h
  · intro q x y h
    rw [reach_insert_eq] at h
    by_cases he : q=k
    · subst q
      cases hxy : reachAt s k x y with
      | true => exact hv.reach k x y hxy
      | false =>
        cases hxa : reachAt s k x a with
        | false => simp [hxy,hxa] at h
        | true =>
          cases hby : reachAt s k b y with
          | false => simp [hxy,hxa,hby] at h
          | true =>
            exact Relation.ReflTransGen.trans
              (Relation.ReflTransGen.trans (hv.reach k x a hxa) hnew)
              (hv.reach k b y hby)
    · exact hv.reach q x y (by simpa only [if_neg he] using h)

def writeArc (s : State) (a b : P7) (k : Hue) : State :=
  {s with actual := Vector.ofFn fun x => Vector.ofFn fun y =>
    if x=a ∧ y=b then some k else arcAt s x y}

theorem arc_write_eq (s : State) (a b x y : P7) (k : Hue) :
    arcAt (writeArc s a b k) x y =
      if x=a ∧ y=b then some k else arcAt s x y := by
  simp [arcAt,writeArc]

theorem write_arc_valid {G : Digraph P7} {c : P7→P7→Hue} {s : State}
    (hv : Valid G c s) {a b : P7} {k : Hue} (ha : G.Adj a b) (hc : c a b=k) :
    Valid G c (writeArc s a b k) := by
  refine ⟨?_,?_⟩
  · intro x y q h
    rw [arc_write_eq] at h
    by_cases he : x=a ∧ y=b
    · obtain ⟨rfl,rfl⟩ := he
      have eq : k=q := Option.some.inj (by simpa using h)
      exact ⟨ha,hc.trans eq⟩
    · exact hv.arc x y q (by simpa only [if_neg he] using h)
  · intro q x y h
    exact hv.reach q x y h

def putArc (s : State) (a b : P7) (k : Hue) : State :=
  insertReach (writeArc s a b k) k a b

theorem put_arc_valid {G : Digraph P7} {c : P7→P7→Hue} {s : State}
    (hv : Valid G c s) {a b : P7} {k : Hue} (ha : G.Adj a b) (hc : c a b=k) :
    Valid G c (putArc s a b k) :=
  insert_reach_valid (write_arc_valid hv ha hc)
    (Relation.ReflTransGen.refl.tail ⟨ha,hc⟩)

/-- A checked stored reverse edge is an actual contradiction to strictness. -/
def reachOK (s : State) : Bool :=
  decide (¬ ∃ i : P7, ∃ k : Hue, reachAt s k (i+1) i=true)

theorem reachOK_of_valid {G : Digraph P7} {c : P7→P7→Hue} {s : State}
    (hs : ∀ i, StrictArc G c i (i+1)) (hv : Valid G c s) : reachOK s=true := by
  simp only [reachOK,decide_eq_true_eq]
  rintro ⟨i,k,h⟩
  exact (hs i).2 ⟨k,hv.reach k (i+1) i h⟩

def tryReach (s : State) (k : Hue) (a b : P7) : Option State :=
  let t := insertReach s k a b
  if reachOK t then some t else none

theorem try_reach_actual {G : Digraph P7} {c : P7→P7→Hue}
    (hs : ∀ i, StrictArc G c i (i+1)) {s : State} (hv : Valid G c s)
    {k : Hue} {a b : P7} (hnew : MonoIn G c k a b) :
    tryReach s k a b=some (insertReach s k a b) ∧ Valid G c (insertReach s k a b) := by
  have h := insert_reach_valid hv hnew
  exact ⟨by simp [tryReach,reachOK_of_valid hs h],h⟩

end FCSSWSevenCert
