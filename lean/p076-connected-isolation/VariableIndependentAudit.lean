import VariableActualOptimum
namespace BlockIsolation.Variable
open SimpleGraph
open scoped ENat

/-- Orders of actual graphs satisfying the stated edge threshold. The
optimization concerns these explicit families only, not arbitrary graphs. -/
def variableOrders (q l:ℕ):Set ℕ:={n|∃ t s k:Fin q→ℕ,
  (∀ x,0<t x∧0<s x∧3≤k x)∧(graph t s k).IsEdgeConnected (l:ℕ∞)∧
  Fintype.card (V t s k)=n}

def uniformOrders (q l:ℕ):Set ℕ:={n|∃ t s k:ℕ,
  0<t∧0<s∧3≤k∧(BlockIsolation.graph q t s k).IsEdgeConnected (l:ℕ∞)∧
  Fintype.card (BlockIsolation.V q t s k)=n}

/-- Two actual least orders, with strict difference and the exact number
saved. No parameter-model assumption remains. -/
theorem exact_native_order_comparison (q m:ℕ)(hq:2≤q)(hm:2≤m):
    let l:=targetEdge q m
    IsLeast (variableOrders q l) (q*(l+m+1)+1) ∧
    IsLeast (uniformOrders q l) (q*(l+m+2)) ∧
    q*(l+m+2)-(q*(l+m+1)+1)=q-1 ∧
    q*(l+m+1)+1<q*(l+m+2):=by
  obtain ⟨hex,hmin⟩:=actual_variable_minimum hq hm
  obtain ⟨t,s,k,hp,he,hn,hv,hvn,hi,hcard⟩:=hex
  obtain ⟨hexU,hminU⟩:=uniform_actual_minimum hq hm
  obtain ⟨tu,su,ku,htu,hsu,hku,heu,hcardu⟩:=hexU
  refine ⟨⟨⟨t,s,k,hp,he,hcard⟩,?_⟩,⟨⟨tu,su,ku,htu,hsu,hku,heu,hcardu⟩,?_⟩,
    variable_parameter_savings hq hm⟩
  · intro n hn
    obtain ⟨t',s',k',hp',he',hcard'⟩:=hn
    rw [←hcard']
    exact hmin t' s' k' hp' he'
  · intro n hn
    obtain ⟨t',s',k',ht',hs',hk',he',hcard'⟩:=hn
    rw [←hcard']
    exact hminU t' s' k' ht' hs' hk' he'

theorem exact_native_small_orders :
    IsLeast (variableOrders 2 5) 17 ∧ IsLeast (uniformOrders 2 5) 18 := by
  have h:=exact_native_order_comparison 2 2 (by decide) (by decide)
  exact ⟨by simpa [targetEdge] using h.1,by simpa [targetEdge] using h.2.1⟩

#check exact_variable_original
#check exact_native_order_comparison
#check exact_native_small_orders
#check actual_variable_minimum
#check actual_small_control
#print axioms exact_variable_original
#print axioms raised_actual_attained
#print axioms exact_native_order_comparison
#print axioms exact_native_small_orders
#print axioms actual_variable_minimum
#print axioms actual_small_control
#print axioms uniform_actual_minimum
#print axioms BlockIsolation.exact_uniform_original
end BlockIsolation.Variable

