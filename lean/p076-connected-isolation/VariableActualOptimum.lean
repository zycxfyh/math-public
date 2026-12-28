import VariableEdgeUpper
namespace BlockIsolation.Variable
open SimpleGraph
open scoped BigOperators ENat

/-- Exact original native semantics for all heterogeneous block sizes.
Vertex threshold means all deletions of fewer than l vertices preserve
preconnectedness; the graph order is also explicit. -/
theorem exact_variable_original (q r:ℕ)(t s k:Fin q→ℕ)(hq:2≤q)(hr:0<r)
    (ht:∀ x,0<t x)(hs:∀ x,0<s x)(hk:∀ x,r≤k x):
    Fintype.card (V t s k)=variableGraphOrder t s k ∧
    NativeIsolationExactly (graph t s k) r (2*q) ∧
    (∀ l:ℕ,(graph t s k).IsEdgeConnected (l:ℕ∞)↔
      ∀ x,l≤t x*s x∧l≤k x+s x-1∧l≤(∑ j,t j)-1+s x∧l≤t x*((∑ j,t j)-t x)) ∧
    (∀ l:ℕ,VertexConnectedAtLeast (graph t s k) l↔∀ x,l≤t x∧l≤s x):=by
  refine ⟨order_eq,exact_isolation ht hs hr hk,?_,?_⟩
  · intro l; exact edge_iff hq ht hs (fun x=>hr.trans_le (hk x))
  · intro l; exact vertex_iff hq ht (fun x=>hr.trans_le (hk x))

theorem actual_feasible_iff {q:ℕ}(t s k:Fin q→ℕ)(hq:2≤q)(l:ℕ)
    (hpos:∀ x,0<t x∧0<s x∧3≤k x):
    (graph t s k).IsEdgeConnected (l:ℕ∞) ↔ VariableCutFeasible t s k l:=by
  have hk : ∀ x,0<k x := fun x=>by have hx:=(hpos x).2.2;omega
  have hh : (graph t s k).IsEdgeConnected (l:ℕ∞) ↔ CutConstraints t s k l :=
    edge_iff hq (fun x=>(hpos x).1) (fun x=>(hpos x).2.1) hk
  exact hh.trans ⟨fun hc=>⟨hpos,hc⟩,fun hc=>hc.2⟩

theorem actual_order_lower {q m:ℕ}(hq:2≤q)(hm:2≤m)(t s k:Fin q→ℕ)
    (hpos:∀ x,0<t x∧0<s x∧3≤k x)
    (he:(graph t s k).IsEdgeConnected (targetEdge q m:ℕ∞)):
    q*(targetEdge q m+m+1)+1≤Fintype.card (V t s k):=by
  rw [order_eq]
  exact variable_feasible_order_lower hq hm t s k ((actual_feasible_iff t s k hq _ hpos).mp he)

theorem raised_actual_attained {q m:ℕ}(hq:2≤q)(hm:2≤m)(first:Fin q):
    let l:=targetEdge q m
    let t:=raisedConnectors first m
    let s:Fin q→ℕ:=fun _=>l-2
    let k:Fin q→ℕ:=fun _=>3
    (graph t s k).IsEdgeConnected (l:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected ((l+1:ℕ):ℕ∞) ∧
    VertexConnectedAtLeast (graph t s k) m ∧
    ¬VertexConnectedAtLeast (graph t s k) (m+1) ∧
    NativeIsolationExactly (graph t s k) 3 (2*q) ∧
    Fintype.card (V t s k)=q*(l+m+1)+1:=by
  let l:=targetEdge q m
  let t:=raisedConnectors first m
  let s:Fin q→ℕ:=fun _=>l-2
  let k:Fin q→ℕ:=fun _=>3
  have hf:VariableCutFeasible t s k l:=raised_feasible hq hm first
  have hpos:=hf.1
  have ht:∀ x,0<t x:=fun x=>(hpos x).1
  have hs:∀ x,0<s x:=fun x=>(hpos x).2.1
  have hk:∀ x,0<k x:=fun x=>by have hh:=(hpos x).2.2;omega
  have hl:5≤l:=targetEdge_ge_five hq hm
  have h2:2*m≤m*m:=Nat.mul_le_mul_right _ hm
  have h3:m*m≤(q-1)*m*m:=by
    have h:1*m≤(q-1)*m:=Nat.mul_le_mul_right _ (by omega)
    simpa using Nat.mul_le_mul_right m h
  have hls:m≤l-2:=by
    have he:l=(q-1)*m*m+1:=rfl
    omega
  -- Use the original edge/vertex predicates, not the arithmetic model alone.
  refine ⟨(actual_feasible_iff t s k hq l hpos).mpr hf,?_,?_,?_, exact_isolation ht hs (by decide) (fun x=>(hpos x).2.2),?_⟩
  · intro hn
    have hh:=((edge_iff (l:=l+1) hq ht hs hk).mp hn first).2.1
    change l+1≤3+(l-2)-1 at hh
    omega
  · apply (vertex_iff (l:=m) hq ht hk).mpr
    intro i
    exact ⟨by unfold t raisedConnectors; omega,hls⟩
  · intro hn
    obtain ⟨y,hy⟩:=other_group hq first
    have hh:=((vertex_iff (l:=m+1) hq ht hk).mp hn y).1
    change m+1≤raisedConnectors first m y at hh
    simp [raisedConnectors,Ne.symm hy] at hh
  · rw [order_eq]
    exact variable_order_attained hq hm first

/-- The true native heterogeneous-family optimum, witnessed with exact edge
and vertex thresholds and total 3-clique isolation, and minimal among all
positive heterogeneous parameter arrays with k_i≥3 and edge threshold≥l. -/
theorem actual_variable_minimum {q m:ℕ}(hq:2≤q)(hm:2≤m):
    (∃ t s k:Fin q→ℕ, (∀ x,0<t x∧0<s x∧3≤k x) ∧
      (graph t s k).IsEdgeConnected (targetEdge q m:ℕ∞) ∧
      ¬(graph t s k).IsEdgeConnected ((targetEdge q m+1:ℕ):ℕ∞) ∧
      VertexConnectedAtLeast (graph t s k) m ∧
      ¬VertexConnectedAtLeast (graph t s k) (m+1) ∧
      NativeIsolationExactly (graph t s k) 3 (2*q) ∧
      Fintype.card (V t s k)=q*(targetEdge q m+m+1)+1) ∧
    ∀ t s k:Fin q→ℕ,(∀ x,0<t x∧0<s x∧3≤k x)→
      (graph t s k).IsEdgeConnected (targetEdge q m:ℕ∞)→
      q*(targetEdge q m+m+1)+1≤Fintype.card (V t s k):=by
  let first:Fin q:=⟨0,by omega⟩
  exact ⟨⟨_,_,_,(raised_feasible hq hm first).1,raised_actual_attained hq hm first⟩,
    fun t s k hp he=>actual_order_lower hq hm t s k hp he⟩

/-- Concrete 17-vertex example with all exact native thresholds. -/
theorem actual_small_control :
    let t:=raisedConnectors (⟨0,by decide⟩:Fin 2) 2
    let s:Fin 2→ℕ:=fun _=>3
    let k:Fin 2→ℕ:=fun _=>3
    (graph t s k).IsEdgeConnected (5:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected (6:ℕ∞) ∧
    VertexConnectedAtLeast (graph t s k) 2 ∧
    ¬VertexConnectedAtLeast (graph t s k) 3 ∧
    NativeIsolationExactly (graph t s k) 3 4 ∧
    Fintype.card (V t s k)=17:=by
  simpa [targetEdge] using (raised_actual_attained (q:=2) (m:=2) (by decide) (by decide) ⟨0,by decide⟩)

#print axioms exact_variable_original
#print axioms actual_order_lower
#print axioms raised_actual_attained
#print axioms actual_variable_minimum
#print axioms actual_small_control
end BlockIsolation.Variable

