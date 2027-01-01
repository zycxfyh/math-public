import OPL181Enum

namespace OPL181

/-- Labels A B C D E F G I J K L M N O P Q R S, indexed 0..17.
    Topology from Agarsky; these edge weights are an independently derived candidate. -/
def edgeTable (x : Vertex) : List (Vertex × Nat) :=
  match x.val with
  | 0 => [(1,4),(8,11),(14,1)]
  | 1 => [(0,4),(9,10),(13,1)]
  | 2 => [(3,3),(10,10),(14,1)]
  | 3 => [(2,3),(12,10),(16,1)]
  | 4 => [(7,1),(10,1),(13,6)]
  | 5 => [(7,12),(8,1),(15,1)]
  | 6 => [(7,1),(11,1),(15,10)]
  | 7 => [(4,1),(5,12),(6,1)]
  | 8 => [(0,11),(5,1),(9,1)]
  | 9 => [(1,10),(8,1)]
  | 10 => [(2,10),(4,1),(12,3)]
  | 11 => [(6,1),(12,1)]
  | 12 => [(3,10),(10,3),(11,1)]
  | 13 => [(1,1),(4,6),(17,6)]
  | 14 => [(0,1),(2,1),(17,18)]
  | 15 => [(5,1),(6,10),(17,2)]
  | 16 => [(3,1),(17,7)]
  | 17 => [(13,6),(14,18),(15,2),(16,7)]
  | _ => []

def neighbors (x : Vertex) : List Vertex := (edgeTable x).map Prod.fst

def edgeWeight (x y : Vertex) : Nat :=
  (((edgeTable x).find? (fun p => p.1 == y)).map Prod.snd).getD 0

def pathWeight : List Vertex → Nat
  | [] => 0
  | [_] => 0
  | x::y::r => edgeWeight x y + pathWeight (y::r)

def terminals : List Vertex := [9,11,16]
def arm (x : Vertex) : Nat :=
  if x = 9 then 18 else if x = 11 then 32 else if x = 16 then 26 else 0
def marks : List Vertex := [0,2,4,5,14,17]
def missing (p : List Vertex) : List Vertex := marks.filter (fun x => decide (x ∉ p))

def goodLength (p : List Vertex) (n : Nat) : Prop :=
  n ≤ 138 ∧ (n = 138 → (missing p).length ≤ 1)
instance (p : List Vertex) (n : Nat) : Decidable (goodLength p n) := by
  unfold goodLength
  infer_instance

/-- If a prefix ends at another terminal, it can be used with the two arms. -/
def routeCondition (x : Vertex) (p : List Vertex) : Prop :=
  let y := p.getLastD x
  y ∈ terminals → y ≠ x → goodLength p (arm x + pathWeight p + arm y)

instance (x : Vertex) (p : List Vertex) : Decidable (routeCondition x p) := by
  unfold routeCondition
  infer_instance

/-- End at a branch vertex or in an incident chain other than the full
    last traversed edge. Extension length to an interior endpoint is at most w-1. -/
def oneArmCondition (x : Vertex) (p : List Vertex) : Prop :=
  let y := p.getLastD x
  let prev := p.reverse[1]?
  goodLength p (arm x + pathWeight p) ∧
    ∀ z ∈ neighbors y, some z ≠ prev →
      goodLength p (arm x + pathWeight p + (edgeWeight y z - 1))

instance (x : Vertex) (p : List Vertex) : Decidable (oneArmCondition x p) := by
  unfold oneArmCondition
  infer_instance

def paths (x : Vertex) : List (List Vertex) := enumerate neighbors 17 x [x]

def terminalOK (x : Vertex) : Bool :=
  (paths x).all (fun p => decide (routeCondition x p ∧ oneArmCondition x p))

/-- The six designated routes from Agarsky, retained but reweighted. -/
def sixRoutes : List (List Vertex) :=
  [[9,1,0,8,5,7,6,15,17,13,4,10,2,3,12,11],
   [9,1,0,8,5,7,6,15,17,14,2,10,12,3,16],
   [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3,16],
   [11,12,3,2,10,4,13,1,9,8,0,14,17,16],
   [11,6,15,5,7,4,13,1,9,8,0,14,17,16],
   [11,6,15,5,7,4,13,17,14,2,10,12,3,16]]

def checkChain : List Vertex → Bool
  | [] => true
  | [_] => true
  | x::y::r => decide (y ∈ neighbors x) && checkChain (y::r)

theorem checkChain_sound : ∀ p, checkChain p = true →
    p.IsChain (fun a b => b ∈ neighbors a)
  | [], _ => List.isChain_nil
  | [x], _ => List.isChain_singleton x
  | x::y::r, h => by
    simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact List.isChain_cons_cons.mpr ⟨h.1,checkChain_sound (y::r) h.2⟩

theorem missing_flatMap_bound (ps : List (List Vertex))
    (h : ∀ p ∈ ps, (missing p).length ≤ 1) :
    (ps.flatMap missing).length ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- Five paths, each missing at most one of six marked vertices, share a mark. -/
theorem common_mark_five (ps : List (List Vertex)) (hlen : ps.length ≤ 5)
    (h : ∀ p ∈ ps, (missing p).length ≤ 1) :
    ∃ v ∈ marks, ∀ p ∈ ps, v ∈ p := by
  classical
  by_contra hn
  have hsub : marks.toFinset ⊆ (ps.flatMap missing).toFinset := by
    intro v hv
    have hvm : v ∈ marks := List.mem_toFinset.mp hv
    have hex : ∃ p ∈ ps, v ∉ p := by
      by_contra hno
      apply hn
      refine ⟨v,hvm,?_⟩
      intro p hp
      by_contra hvp
      exact hno ⟨p,hp,hvp⟩
    obtain ⟨p,hp,hvp⟩ := hex
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨p,hp,List.mem_filter.mpr ⟨hvm,by simpa using hvp⟩⟩)
  have hcard := Finset.card_le_card hsub
  have hsize : marks.toFinset.card = 6 := by decide
  rw [hsize] at hcard
  have ha := List.toFinset_card_le (ps.flatMap missing)
  have hb := missing_flatMap_bound ps h
  omega

end OPL181
