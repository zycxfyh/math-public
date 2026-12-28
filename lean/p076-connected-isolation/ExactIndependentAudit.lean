import ExactControls
namespace BlockIsolation
open SimpleGraph
open scoped ENat
/-- Original induced-graph isolation definition, actual edge deletion semantics
and actual induced vertex deletion semantics for the concrete P076 uniform family.
No universal upper bound on all graphs is claimed. -/
theorem exact_uniform_original (q t s k : ℕ)
    (hq : 2 ≤ q) (ht : 0 < t) (hs : 0 < s) (hk : 0 < k) :
    Fintype.card (V q t s k) = q*(t+s+k) ∧
    NativeIsolationExactly (graph q t s k) k (2*q) ∧
    (∀ l : ℕ, (graph q t s k).IsEdgeConnected (l:ℕ∞) ↔
       l≤t*s ∧ l≤k+s-1 ∧ l≤q*t-1+s ∧ l≤t*(q*t-t)) ∧
    (∀ l : ℕ, VertexConnectedAtLeast (graph q t s k) l ↔ l≤min s t) := by
  refine ⟨?_, exact_native_isolation ht hs hk, ?_, ?_⟩
  · simp [V,Nat.add_assoc]
  · intro l
    exact actual_edge_constraints q t s k l hq ht hs hk
  · intro l
    exact vertex_connected_iff_capacity hq ht hs hk l

#check NativeTotal
#check NativeIsolationExactly
#check VertexConnectedAtLeast
#check SimpleGraph.isEdgeConnected_iff
#check exact_uniform_original
#print axioms exact_uniform_original
#print axioms simultaneous_exact
#print axioms small_q_actual
#print axioms connector_regime_actual
#print axioms bridge_regime_actual
#print axioms private_regime_actual
#print axioms group_regime_actual
#print axioms minimal_blocks_actual
end BlockIsolation

