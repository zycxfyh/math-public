import ConnectedSixHall
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace ConnectedSix
universe u
variable {A B E : Type u}

def endpointVertex (l : E→A) (r : E→B) (e : E) (i : Fin 16) : Vertex A B E :=
  if hi : i.val < 14 then .inr (.inr (e,⟨i.val,hi⟩))
  else if i.val=14 then .inl (l e) else .inr (.inl (r e))

def endpointEdge (l : E→A) (r : E→B) (x : E×Fin 22) : Sym2 (Vertex A B E) :=
  Sym2.mk (endpointVertex l r x.1 (ends x.2).1) (endpointVertex l r x.1 (ends x.2).2)

def inflateEndpoints (l : E→A) (r : E→B) : SimpleGraph (Vertex A B E) :=
  SimpleGraph.fromEdgeSet (Set.range (endpointEdge l r))

theorem inflate_eq (l : E→A) (r : E→B) (L : A×Fin 3≃E) (R : B×Fin 3≃E)
    (hL : ∀ x, l (L x)=x.1) (hR : ∀ x, r (R x)=x.1) :
    inflateEndpoints l r = inflated L R := by
  have hl (e : E) : l e=(L.symm e).1 := by simpa using hL (L.symm e)
  have hr (e : E) : r e=(R.symm e).1 := by simpa using hR (R.symm e)
  have he : endpointEdge l r = edge L R := by
    funext x
    simp only [endpointEdge,edge,endpointVertex,vertex,hl,hr]
  simp [inflateEndpoints,inflated,he]

/-- All finite cubic bipartite skeleton incidence presentations, with no assumed
matching, connectedness or simplicity of the skeleton. The replacement graph
is simple because each skeleton edge receives its own fourteen internal vertices. -/
theorem cubic_incidence_converse [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] (l : E→A) (r : E→B)
    (hL : ∀ a, Fintype.card {e : E // l e=a}=3)
    (hR : ∀ b, Fintype.card {e : E // r e=b}=3) :
    HasConnectedSixPartition (inflateEndpoints l r) := by
  obtain ⟨L,R,hl,hr,ha⟩ := aligned_slots l r hL hR
  rw [inflate_eq l r L R hl hr]
  exact aligned_inflated_connected_partition L R ha

variable {V : Type u} (S : SimpleGraph V) (c : V→Bool)
abbrev LeftSide := {v : V // c v=false}
abbrev RightSide := {v : V // c v=true}
abbrev OrientedEdge := {p : LeftSide c × RightSide c // S.Adj p.1.val p.2.val}

def leftEnd (e : OrientedEdge S c) : LeftSide c := e.val.1
def rightEnd (e : OrientedEdge S c) : RightSide c := e.val.2

/-- Native cubic bipartite graph replacement, labelled by its two colour
classes and its oriented edge set. Each original edge occurs exactly once. -/
def inflateBipartite := inflateEndpoints (leftEnd S c) (rightEnd S c)

theorem right_colour (hc : ∀ a b, S.Adj a b → c a ≠ c b)
    {a b : V} (ha : c a=false) (hab : S.Adj a b) : c b=true := by
  have h := hc a b hab
  rw [ha] at h
  cases hb : c b <;> simp_all

theorem left_colour (hc : ∀ a b, S.Adj a b → c a ≠ c b)
    {a b : V} (hb : c b=true) (hab : S.Adj a b) : c a=false := by
  have h := hc a b hab
  rw [hb] at h
  cases ha : c a <;> simp_all

def leftFiber (hc : ∀ a b, S.Adj a b → c a ≠ c b) (a : LeftSide c) :
    {e : OrientedEdge S c // leftEnd S c e=a} ≃ S.neighborSet a.val where
  toFun e := ⟨e.val.val.2.val, by
    have h := e.val.property
    have he := congrArg Subtype.val e.property
    change e.val.val.1.val = a.val at he
    rw [←he]
    exact h⟩
  invFun b := ⟨⟨(a,⟨b.val,right_colour S c hc a.property b.property⟩),b.property⟩,rfl⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext e.property.symm (Subtype.ext rfl)
  right_inv := by intro b; rfl

def rightFiber (hc : ∀ a b, S.Adj a b → c a ≠ c b) (b : RightSide c) :
    {e : OrientedEdge S c // rightEnd S c e=b} ≃ S.neighborSet b.val where
  toFun e := ⟨e.val.val.1.val, by
    have h := e.val.property
    have he := congrArg Subtype.val e.property
    change e.val.val.2.val = b.val at he
    rw [←he]
    exact h.symm⟩
  invFun a := ⟨⟨(⟨a.val,left_colour S c hc b.property (SimpleGraph.Adj.symm a.property)⟩,b),SimpleGraph.Adj.symm a.property⟩,rfl⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Subtype.ext rfl) e.property.symm
  right_inv := by intro a; rfl

/-- Full new sufficient direction of Barát et al.'s Section 6 construction. -/
theorem original_bipartite_cubic_converse [Fintype V] [DecidableRel S.Adj]
    (hc : ∀ a b, S.Adj a b → c a ≠ c b) (hd : ∀ v, S.degree v=3) :
    HasConnectedSixPartition (inflateBipartite S c) := by
  classical
  apply cubic_incidence_converse
  · intro a
    rw [Fintype.card_congr (leftFiber S c hc a),SimpleGraph.card_neighborSet_eq_degree,hd]
  · intro b
    rw [Fintype.card_congr (rightFiber S c hc b),SimpleGraph.card_neighborSet_eq_degree,hd]

-- #print axioms cubic_incidence_converse
-- #print axioms original_bipartite_cubic_converse
end ConnectedSix
