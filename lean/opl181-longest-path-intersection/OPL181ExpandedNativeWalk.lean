import OPL181ExpandedPathUpper
import OPL181ExpandedLiftAggregate
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace OPL181

/-- Bridge native Mathlib walks to the exact literal adjacency-list
    upper theorem; edge count, not vertex count, is preserved. -/
theorem native_walk_upper {a b : ExpandedVertex} (w : expandedGraph.Walk a b)
    (hw : w.IsPath) : w.length≤138 := by
  have hc : w.support.IsChain expandedAdj := w.isChain_adj_support
  have h := concrete_path_upper w.support hw.support_nodup hc
  rw [w.length_support] at h
  omega

/-- Native reverse arrow for every nonempty actual simple list.
    Reuse Mathlib ofSupport and the exact IsPath support criterion. -/
theorem native_list_lift (p : List ExpandedVertex) (hne : p≠[]) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) :
    ∃ a b : ExpandedVertex, ∃ w : expandedGraph.Walk a b,
      w.IsPath ∧ w.support=p ∧ w.length=p.length-1 := by
  have hchain : p.IsChain expandedGraph.Adj := hc
  let w := SimpleGraph.Walk.ofSupport (G := expandedGraph) p hne hchain
  have hs : w.support=p := SimpleGraph.Walk.support_ofSupport _ _
  have hw : w.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    rw [hs]
    exact hn
  have hl := w.length_support
  rw [hs] at hl
  exact ⟨_,_,w,hw,hs,by omega⟩

/-- Exact native longest-path support predicate with arbitrary endpoints.
    A support list is longest only when its typed Walk is an IsPath and
    dominates the lengths of all native paths. -/
def NativeLongestSupport (p : List ExpandedVertex) : Prop :=
  ∃ a b : ExpandedVertex, ∃ w : expandedGraph.Walk a b,
    w.IsPath ∧ w.support=p ∧
      ∀ (x y : ExpandedVertex) (q : expandedGraph.Walk x y), q.IsPath → q.length≤w.length

theorem support_138_longest (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) (hl : p.length-1=138) :
    NativeLongestSupport p := by
  have hne : p≠[] := by
    intro h
    rw [h] at hl
    simp at hl
  obtain ⟨a,b,w,hw,hs,hwl⟩ := native_list_lift p hne hn hc
  refine ⟨a,b,w,hw,hs,?_⟩
  intro x y q hq
  rw [hwl,hl]
  exact native_walk_upper q hq

theorem native_walk_138_exists :
    ∃ a b : ExpandedVertex, ∃ w : expandedGraph.Walk a b, w.IsPath ∧ w.length=138 := by
  have hne : concreteRoute1≠[] := by
    intro h
    have H := concreteRoute1_length
    rw [h] at H
    simp at H
  obtain ⟨a,b,w,hw,_,hl⟩ := native_list_lift concreteRoute1 hne
    concreteRoute1_nodup concreteRoute1_chain
  exact ⟨a,b,w,hw,hl.trans concreteRoute1_length⟩

theorem native_longest_support_valid (p : List ExpandedVertex)
    (h : NativeLongestSupport p) :
    p.Nodup ∧ p.IsChain expandedAdj ∧ p.length-1=138 := by
  obtain ⟨a,b,w,hw,hs,hmax⟩ := h
  have hupper := native_walk_upper w hw
  obtain ⟨x,y,q,hq,hql⟩ := native_walk_138_exists
  have hlower := hmax x y q hq
  have hl : w.length=138 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [← hs]
    exact hw.support_nodup
  · rw [← hs]
    exact w.isChain_adj_support
  · rw [← hs,w.length_support]
    omega

theorem native_six_longest : ∀ p∈concreteSixRoutes, NativeLongestSupport p := by
  intro p hp
  obtain ⟨hn,hc,hl⟩ := concrete_six_valid p hp
  exact support_138_longest p hn hc hl

theorem native_five_longest_common (ps : List (List ExpandedVertex))
    (hcount : ps.length≤5) (h : ∀ p∈ps, NativeLongestSupport p) :
    ∃ v∈marks, ∀ p∈ps, Sum.inl v∈p :=
  concrete_five_ties_common ps hcount
    (fun p hp => native_longest_support_valid p (h p hp))

end OPL181
