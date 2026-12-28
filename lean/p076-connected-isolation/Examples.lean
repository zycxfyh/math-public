import LargeConnectivity
namespace BlockIsolation
open SimpleGraph

/-- Within the block-capacity construction, at least l+3 vertices per
    constituent are necessary when k>=3 and t,s>0. The large-l family
    realizes equality whenever 2k<=l+2. Not a bound for arbitrary graphs. -/
theorem capacity_minimum_large (k l s t : ℕ) (hk : 3≤k) (ht : 0<t)
    (hu : l+1≤k+s) (hb : l≤s*t) : l+3≤k+s+t := by
  by_cases h : t=1
  · subst t; simp at hb; omega
  · omega

theorem vertex_sample :
    VertexConnectedAtLeast (graph 2 2 2 3) 2 ∧
    ¬VertexConnectedAtLeast (graph 2 2 2 3) 3 ∧
    NativeIsolationExactly (graph 2 2 2 3) 3 4 ∧
    Fintype.card (V 2 2 2 3)=14 := by
  obtain ⟨h1,h2,h3,h4,_,_⟩ := vertex_family_exact 2 3 2 (by decide) (by decide) (by decide)
  exact ⟨h1,h2,h3,h4⟩

theorem edge_sample :
    (graph 2 2 1 3).IsEdgeConnected 2 ∧
    ¬(graph 2 2 1 3).IsEdgeConnected 3 ∧
    NativeIsolationExactly (graph 2 2 1 3) 3 4 ∧
    Fintype.card (V 2 2 1 3)=12 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := edge_family_exact 2 3 2 (by decide) (by decide) (by decide) (by decide)
  exact ⟨h1,h2,h3,h4⟩

/-- For l=4, k=3 the balanced two-by-two bridge is stronger than the
    single connector denominator k+l+1. -/
theorem square_sample :
    (graph 3 2 2 3).IsEdgeConnected 4 ∧
    ¬(graph 3 2 2 3).IsEdgeConnected 5 ∧
    NativeIsolationExactly (graph 3 2 2 3) 3 6 ∧
    Fintype.card (V 3 2 2 3)=21 := by
  exact square_edge_family 3 3 2 (by decide) (by decide) (by decide) (by decide)

theorem large_sample :
    (graph 4 2 4 3).IsEdgeConnected 6 ∧
    ¬(graph 4 2 4 3).IsEdgeConnected 7 ∧
    NativeIsolationExactly (graph 4 2 4 3) 3 8 ∧
    Fintype.card (V 4 2 4 3)=36 := by
  exact large_connectivity_family 4 3 6 (by decide) (by decide) (by decide) (by decide)

#print axioms capacity_minimum_large
#print axioms vertex_sample
#print axioms edge_sample
#print axioms square_sample
#print axioms large_sample
end BlockIsolation

