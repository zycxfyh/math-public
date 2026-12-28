import Mathlib.Tactic
namespace CubeCover4

/-- Integer coefficient witness for a genuine affine hyperplane in R^4. -/
structure Plane where
  a : Int
  b : Int
  c : Int
  d : Int
  rhs : Int
deriving DecidableEq, Repr

def nz (p : Plane) : Bool :=
  p.a != 0 || p.b != 0 || p.c != 0 || p.d != 0

def coord (v i : Nat) : Int := if v.testBit i then 1 else 0

def onPlane (p : Plane) (v : Nat) : Bool :=
  decide (p.a*coord v 0 + p.b*coord v 1 + p.c*coord v 2 + p.d*coord v 3 = p.rhs)

def bitUnion : List Nat → Nat
  | [] => 0
  | x::xs => x ||| bitUnion xs

theorem union_bit (xs : List Nat) (v : Nat) :
    (bitUnion xs).testBit v = true ↔ ∃ x ∈ xs, x.testBit v = true := by
  induction xs with
  | nil => simp [bitUnion]
  | cons x xs ih =>
    simp [bitUnion,Nat.testBit_or,Bool.or_eq_true,ih]

def planeMask (p : Plane) : Nat :=
  bitUnion (((List.range 16).filter (onPlane p)).map (fun i => 2^i))

theorem planeMask_bit (p : Plane) (v : Nat) (hv : v<16) :
    (planeMask p).testBit v = onPlane p v := by
  apply Bool.eq_iff_iff.mpr
  rw [planeMask,union_bit]
  simp [Nat.testBit_two_pow,hv]

/-- Data-independent lookup to avoid linear scanning 536 witnesses. -/
inductive Table where
  | empty
  | leaf (mask : Nat) (p : Plane)
  | node (l r : Table)
deriving Repr

def lookup : Table → Nat → Option (Nat × Plane)
  | .empty, _ => none
  | .leaf mask p, k => if k=0 then some (mask,p) else none
  | .node l r, k => if k%2=0 then lookup l (k/2) else lookup r (k/2)

def goodTable : Table → Bool
  | .empty => true
  | .leaf mask p => nz p && decide (mask=planeMask p)
  | .node l r => goodTable l && goodTable r

theorem lookup_sound (t : Table) (k : Nat) (m : Nat) (p : Plane)
    (ht : goodTable t = true) (hk : lookup t k = some (m,p)) :
    nz p = true ∧ m = planeMask p := by
  induction t generalizing k with
  | empty => simp [lookup] at hk
  | leaf m' p' =>
    by_cases hz : k=0
    · simp [lookup,hz] at hk
      obtain ⟨rfl,rfl⟩ := hk
      simpa [goodTable] using ht
    · simp [lookup,hz] at hk
  | node l r ihl ihr =>
    have h : goodTable l = true ∧ goodTable r = true := by simpa only [goodTable,Bool.and_eq_true] using ht
    by_cases hz : k%2=0
    · exact ihl _ h.1 (by simpa [lookup,hz] using hk)
    · exact ihr _ h.2 (by simpa [lookup,hz] using hk)

def getMask (t : Table) (k : Nat) : Nat :=
  (lookup t k).map Prod.fst |>.getD 0

/-- Missing table entries have zero mask, therefore can only be harmless
    placeholders; for the upper bound they are filtered away. -/
def getPlanes (t : Table) (ks : List Nat) : List Plane :=
  ks.filterMap (fun k => (lookup t k).map Prod.snd)

theorem getPlanes_length (t : Table) (ks : List Nat) :
    (getPlanes t ks).length ≤ ks.length := List.length_filterMap_le ..

theorem getPlanes_nz (t : Table) (ht : goodTable t=true) (ks : List Nat) :
    ∀ p ∈ getPlanes t ks, nz p=true := by
  intro p hp
  obtain ⟨k,hk,hp⟩ := List.mem_filterMap.mp hp
  cases h : lookup t k with
  | none => simp [h] at hp
  | some q =>
    rcases q with ⟨m,p'⟩
    simp [h] at hp
    subst p'
    exact (lookup_sound t k m p ht h).1

theorem getPlanes_mask (t : Table) (ht : goodTable t=true) (ks : List Nat) (v : Nat) (hv : v<16) :
    (bitUnion (ks.map (getMask t))).testBit v=true ↔
    ∃ p ∈ getPlanes t ks, onPlane p v=true := by
  rw [union_bit]
  simp only [List.mem_map,exists_exists_and_eq_and,getPlanes,List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,hv'⟩
    cases h : lookup t k with
    | none => simp [getMask,h] at hv'
    | some q =>
      rcases q with ⟨m,p⟩
      have hm := (lookup_sound t k m p ht h).2
      refine ⟨p,⟨k,hk,by simp [h]⟩,?_⟩
      simpa [getMask,h,hm,planeMask_bit p v hv] using hv'
  · rintro ⟨p,⟨k,hk,he⟩,hv'⟩
    refine ⟨k,hk,?_⟩
    cases h : lookup t k with
    | none => simp [h] at he
    | some q =>
      rcases q with ⟨m,p'⟩
      simp [h] at he
      subst p'
      have hm := (lookup_sound t k m p ht h).2
      simpa [getMask,h,hm,planeMask_bit p v hv] using hv'

/-- A target is a bitmask on the 16 actual cube vertices. -/
def ExactCover (m bound : Nat) : Prop :=
  ∃ ps : List Plane, ps.length ≤ bound ∧ (∀ p ∈ ps, nz p = true) ∧
    ∀ v<16, m.testBit v = true ↔ ∃ p ∈ ps, onPlane p v=true

def nearFull (m : Nat) : Bool := (List.range 16).any (fun v => decide (m=65535-2^v))

def check (t : Table) (m : Nat) (ks : List Nat) : Bool :=
  decide (ks.length ≤ (if nearFull m then 4 else 3)) &&
   decide (bitUnion (ks.map (getMask t)) = m)

theorem check_sound (t : Table) (ht : goodTable t=true) (m : Nat) (ks : List Nat)
    (h : check t m ks=true) : ExactCover m (if nearFull m then 4 else 3) := by
  have h' : decide (ks.length ≤ (if nearFull m then 4 else 3)) = true ∧ decide (bitUnion (ks.map (getMask t)) = m) = true := by simpa only [check,Bool.and_eq_true] using h
  have hlen := of_decide_eq_true h'.1
  have heq := of_decide_eq_true h'.2
  refine ⟨getPlanes t ks,(getPlanes_length t ks).trans hlen,getPlanes_nz t ht ks,?_⟩
  intro v hv
  rw [← heq]
  exact getPlanes_mask t ht ks v hv

def checkRange (t : Table) : Nat → List (List Nat) → Bool
  | _, [] => true
  | m, ks::kss => check t m ks && checkRange t (m+1) kss

theorem range_sound (t : Table) (ht : goodTable t=true) (m : Nat) (kss : List (List Nat))
    (h : checkRange t m kss=true) :
    ∀ j<kss.length, ExactCover (m+j) (if nearFull (m+j) then 4 else 3) := by
  induction kss generalizing m with
  | nil => simp
  | cons ks kss ih =>
    intro j hj
    have h' : check t m ks = true ∧ checkRange t (m+1) kss = true := by simpa only [checkRange,Bool.and_eq_true] using h
    cases j with
    | zero => simpa using check_sound t ht m ks h'.1
    | succ j =>
      have hh := ih (m+1) h'.2 j (by simpa using hj)
      rw [show m+1+j = m+(j+1) by omega] at hh; exact hh
end CubeCover4



