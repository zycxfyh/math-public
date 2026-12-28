/- Explicit regime controls, no graph enumeration. Candidate NOT compiled.
   Strict dominance of all four different cuts, and a small-q family that
   the earlier sufficient core-clique condition excluded. -/
import ExactConnectivityUpper
namespace BlockIsolation
open SimpleGraph
open scoped ENat

theorem bridge_regime : exactEdgeCapacity 3 2 2 4=4:=by decide
theorem private_regime : exactEdgeCapacity 3 3 3 3=5:=by decide
theorem connector_regime : exactEdgeCapacity 3 3 5 10=13:=by decide
theorem group_regime : exactEdgeCapacity 2 3 6 6=9:=by decide
theorem small_q_regime : exactEdgeCapacity 2 2 2 3=4:=by decide
theorem minimal_blocks : exactEdgeCapacity 2 1 1 1=1:=by decide

theorem small_q_actual : (graph 2 2 2 3).IsEdgeConnected (4:ℕ∞)∧
    ¬(graph 2 2 2 3).IsEdgeConnected (5:ℕ∞)∧
    NativeIsolationExactly (graph 2 2 2 3) 3 4 ∧ Fintype.card (V 2 2 2 3)=14:=by
  obtain ⟨he,hn⟩:=edge_connected_exact (q:=2) (t:=2) (s:=2) (k:=3)
    (by decide) (by decide) (by decide) (by decide)
  rw [small_q_regime] at he hn
  exact ⟨he,by simpa using hn,by simpa using (exact_native_isolation (q:=2) (t:=2) (s:=2) (k:=3)
    (by decide) (by decide) (by decide)),by decide⟩

/-- In the strict connector-degree regime, earlier sufficient bound
    l+1≤qt fails by five. -/
theorem connector_regime_actual :
    (graph 3 3 5 10).IsEdgeConnected (13:ℕ∞)∧
    ¬(graph 3 3 5 10).IsEdgeConnected (14:ℕ∞):=by
  obtain ⟨he,hn⟩:=edge_connected_exact (q:=3) (t:=3) (s:=5) (k:=10)
    (by decide) (by decide) (by decide) (by decide)
  rw [connector_regime] at he hn
  exact ⟨he,by simpa using hn⟩

/-- Exact capacity criterion, not just a sufficient condition. -/
theorem capacity_iff (q t s k l:ℕ):
    l≤exactEdgeCapacity q t s k↔
      l≤t*s∧l≤k+s-1∧l≤q*t-1+s∧l≤t*(q*t-t):=by
  unfold exactEdgeCapacity
  omega

/-- Both sides of each exact edge threshold, not only the arithmetic minimum. -/
theorem bridge_regime_actual : (graph 3 2 2 4).IsEdgeConnected (4:ℕ∞)∧
    ¬(graph 3 2 2 4).IsEdgeConnected (5:ℕ∞):=by
  obtain ⟨he,hn⟩:=edge_connected_exact (q:=3) (t:=2) (s:=2) (k:=4)
    (by decide) (by decide) (by decide) (by decide)
  rw [bridge_regime] at he hn
  exact ⟨he,by simpa using hn⟩

theorem private_regime_actual : (graph 3 3 3 3).IsEdgeConnected (5:ℕ∞)∧
    ¬(graph 3 3 3 3).IsEdgeConnected (6:ℕ∞):=by
  obtain ⟨he,hn⟩:=edge_connected_exact (q:=3) (t:=3) (s:=3) (k:=3)
    (by decide) (by decide) (by decide) (by decide)
  rw [private_regime] at he hn
  exact ⟨he,by simpa using hn⟩

theorem group_regime_actual : (graph 2 3 6 6).IsEdgeConnected (9:ℕ∞)∧
    ¬(graph 2 3 6 6).IsEdgeConnected (10:ℕ∞):=by
  obtain ⟨he,hn⟩:=edge_connected_exact (q:=2) (t:=3) (s:=6) (k:=6)
    (by decide) (by decide) (by decide) (by decide)
  rw [group_regime] at he hn
  exact ⟨he,by simpa using hn⟩

theorem minimal_blocks_actual : (graph 2 1 1 1).IsEdgeConnected (1:ℕ∞)∧
    ¬(graph 2 1 1 1).IsEdgeConnected (2:ℕ∞)∧
    VertexConnectedAtLeast (graph 2 1 1 1) 1∧
    ¬VertexConnectedAtLeast (graph 2 1 1 1) 2:=by
  obtain ⟨he,hn⟩:=edge_connected_exact (q:=2) (t:=1) (s:=1) (k:=1)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hv,hvn⟩:=vertex_connected_exact (q:=2) (t:=1) (s:=1) (k:=1)
    (by decide) (by decide) (by decide) (by decide)
  rw [minimal_blocks] at he hn
  exact ⟨he,by simpa using hn,by simpa using hv,by simpa using hvn⟩

theorem actual_edge_constraints (q t s k l:ℕ)(hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k) :
    (graph q t s k).IsEdgeConnected (l:ℕ∞)↔
      l≤t*s∧l≤k+s-1∧l≤q*t-1+s∧l≤t*(q*t-t):=
  (edge_connected_iff_capacity hq ht hs hk l).trans (capacity_iff q t s k l)

#print axioms bridge_regime_actual
#print axioms private_regime_actual
#print axioms group_regime_actual
#print axioms minimal_blocks_actual
#print axioms actual_edge_constraints
#print axioms small_q_actual
#print axioms connector_regime_actual
#print axioms capacity_iff
end BlockIsolation
