import BoundaryControls
namespace BlockIsolation
open SimpleGraph

/-- For every q>=2, k>=3, l>=2, an exactly l-vertex-connected graph
    of order q(k+2l) has total k-clique isolation number exactly 2q.
    Thus an order-uniform upper bound over l-connected graphs must
    have asymptotic coefficient at least 2/(k+2l). -/
theorem vertex_family_exact (q k l : ℕ) (hq : 2≤q) (hk : 3≤k) (hl : 2≤l) :
    VertexConnectedAtLeast (graph q l l k) l ∧
    ¬ VertexConnectedAtLeast (graph q l l k) (l+1) ∧
    NativeIsolationExactly (graph q l l k) k (2*q) ∧
    Fintype.card (V q l l k)=q*(k+2*l) ∧
    k+2<Fintype.card (V q l l k) ∧ l<Fintype.card (V q l l k) := by
  obtain ⟨hconn,hiso,hcard,hn,hl'⟩ := vertex_family q k l hq hk hl
  exact ⟨hconn,vertex_not_next (by omega) (by omega) (by omega),hiso,hcard,hn,hl'⟩

/-- Exactly l-edge-connected graph family for 2<=l<=k, with exact ratio
    2/(k+l+1). Uses Mathlib's arbitrary edge-deletion definition. -/
theorem edge_family_exact (q k l : ℕ) (hq : 2≤q) (hk : 3≤k) (hl : 2≤l) (hlk : l≤k) :
    (graph q l 1 k).IsEdgeConnected (l : ℕ∞) ∧
    ¬ (graph q l 1 k).IsEdgeConnected ((l+1 : ℕ) : ℕ∞) ∧
    NativeIsolationExactly (graph q l 1 k) k (2*q) ∧
    Fintype.card (V q l 1 k)=q*(k+l+1) ∧
    k+2<Fintype.card (V q l 1 k) := by
  obtain ⟨hconn,hiso,hcard,hn⟩ := edge_family q k l hq hk hl hlk
  refine ⟨hconn,?_,hiso,hcard,hn⟩
  simpa using (edge_not_next (s:=1) (q:=q) (t:=l) (k:=k) (by omega) (by omega) (by omega))

/-- A nonasymptotic family works for any parameters meeting the clique
    and bridge capacities; q may grow without bound. -/
theorem edge_family_capacity (q k t s l : ℕ)
    (hq : 2≤q) (hk : 3≤k) (ht : 0<t) (hs : 0<s)
    (hl : 0<l) (hc : l+1≤q*t) (hu : l+1≤k+s) (hbridge : l≤s*t) :
    (graph q t s k).IsEdgeConnected (l : ℕ∞) ∧
    ¬(graph q t s k).IsEdgeConnected ((t*s+1 : ℕ) : ℕ∞) ∧
    NativeIsolationExactly (graph q t s k) k (2*q) ∧
    Fintype.card (V q t s k)=q*(k+s+t) ∧
    k+2<Fintype.card (V q t s k) := by
  obtain ⟨hconn,hiso,hcard,hn⟩ := edge_family_general q k t s l hq hk ht hs hl hc hu hbridge
  exact ⟨hconn,edge_not_next (by omega) ht (by omega),hiso,hcard,hn⟩
#print axioms vertex_family_exact
#print axioms edge_family_exact
#print axioms edge_family_capacity
end BlockIsolation

