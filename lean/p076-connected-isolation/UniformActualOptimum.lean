import VariableParameterOptimum
namespace BlockIsolation
open SimpleGraph
open scoped ENat

theorem uniform_connector_lower {q m t s k:ℕ} (hq:2≤q) (hm:2≤m)
    (ht:0<t) (hs:0<s) (hk:3≤k)
    (he:(graph q t s k).IsEdgeConnected (targetEdge q m:ℕ∞)) :
    m+1≤t := by
  have hcut := ((actual_edge_constraints q t s k (targetEdge q m) hq ht hs (by omega)).mp he).2.2.2
  rw [mul_sub_one q t (by omega)] at hcut
  by_contra hn
  have htm:t≤m:=by omega
  have he1:(q-1)*t≤(q-1)*m:=Nat.mul_le_mul_left _ htm
  have he2:(q-1)*t*t≤(q-1)*m*m:=Nat.mul_le_mul he1 htm
  rw [show t*((q-1)*t)=(q-1)*t*t by ring] at hcut
  unfold targetEdge at hcut
  omega

theorem uniform_actual_order_lower {q m t s k:ℕ} (hq:2≤q) (hm:2≤m)
    (ht:0<t) (hs:0<s) (hk:3≤k)
    (he:(graph q t s k).IsEdgeConnected (targetEdge q m:ℕ∞)) :
    q*(targetEdge q m+m+2)≤Fintype.card (V q t s k) := by
  have hT:=uniform_connector_lower hq hm ht hs hk he
  have hlocal:=((actual_edge_constraints q t s k (targetEdge q m) hq ht hs (by omega)).mp he).2.1
  have hp:targetEdge q m+m+2≤t+s+k:=by omega
  rw [(exact_uniform_original q t s k hq ht hs (by omega)).1]
  exact Nat.mul_le_mul_left q hp

theorem uniform_actual_attained {q m:ℕ} (hq:2≤q) (hm:2≤m) :
    let l:=targetEdge q m
    (graph q (m+1) (l-2) 3).IsEdgeConnected (l:ℕ∞) ∧
    ¬(graph q (m+1) (l-2) 3).IsEdgeConnected ((l+1:ℕ):ℕ∞) ∧
    NativeIsolationExactly (graph q (m+1) (l-2) 3) 3 (2*q) ∧
    Fintype.card (V q (m+1) (l-2) 3)=q*(l+m+2) := by
  let l:=targetEdge q m
  have hl:5≤l:=targetEdge_ge_five hq hm
  have hqp : m+1≤q*(m+1) := by
    have h:1*(m+1)≤q*(m+1):=Nat.mul_le_mul_right _ (by omega)
    simpa using h
  have hpos : 1≤(q-1)*(m+1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hmon : (q-1)*m≤(q-1)*(m+1) := Nat.mul_le_mul_left _ (by omega)
  have hmon2 : (q-1)*m*m≤(q-1)*(m+1)*m := Nat.mul_le_mul_right _ hmon
  have hex : (q-1)*(m+1)*(m+1)=(q-1)*(m+1)*m+(q-1)*(m+1) := by ring
  have hprod : l≤(m+1)*(l-2) := by
    have h2:2*(l-2)≤(m+1)*(l-2):=Nat.mul_le_mul_right _ (by omega)
    omega
  have he: (graph q (m+1) (l-2) 3).IsEdgeConnected (l:ℕ∞):=by
    apply (actual_edge_constraints q (m+1) (l-2) 3 l hq (by omega) (by omega) (by decide)).mpr
    refine ⟨hprod,by omega,by omega,?_⟩
    rw [mul_sub_one q (m+1) (by omega)]
    rw [show (m+1)*((q-1)*(m+1))=(q-1)*(m+1)*(m+1) by ring]
    change (q-1)*m*m+1≤(q-1)*(m+1)*(m+1)
    omega
  refine ⟨he,?_,exact_native_isolation (by omega) (by omega) (by decide),?_⟩
  · intro hn
    have hh:=((actual_edge_constraints q (m+1) (l-2) 3 (l+1) hq (by omega) (by omega) (by decide)).mp hn).2.1
    omega
  · rw [(exact_uniform_original q (m+1) (l-2) 3 hq (by omega) (by omega) (by decide)).1]
    congr 1
    omega

theorem uniform_actual_minimum {q m : ℕ} (hq:2≤q) (hm:2≤m) :
    (∃ t s k : ℕ, 0<t ∧ 0<s ∧ 3≤k ∧
      (graph q t s k).IsEdgeConnected (targetEdge q m:ℕ∞) ∧
      Fintype.card (V q t s k)=q*(targetEdge q m+m+2)) ∧
    ∀ t s k : ℕ, 0<t → 0<s → 3≤k →
      (graph q t s k).IsEdgeConnected (targetEdge q m:ℕ∞) →
      q*(targetEdge q m+m+2)≤Fintype.card (V q t s k) := by
  have hl:=targetEdge_ge_five hq hm
  have he:=uniform_actual_attained hq hm
  exact ⟨⟨m+1,targetEdge q m-2,3,by omega,by omega,by omega,he.1,he.2.2.2⟩,
    fun t s k ht hs hk h=>uniform_actual_order_lower hq hm ht hs hk h⟩

/-- Exact difference between the two optimization objectives. The variable
side is currently an arithmetic feasibility theorem, not native graph equality. -/
theorem variable_parameter_savings {q m : ℕ} (hq:2≤q) (hm:2≤m) :
    q*(targetEdge q m+m+2) - (q*(targetEdge q m+m+1)+1)=q-1 ∧
    q*(targetEdge q m+m+1)+1<q*(targetEdge q m+m+2) := by
  have h : q*(targetEdge q m+m+2)=q*(targetEdge q m+m+1)+q := by ring
  omega

theorem parameter_small_control :
    targetEdge 2 2=5 ∧
    2*(targetEdge 2 2+2+1)+1=17 ∧
    2*(targetEdge 2 2+2+2)=18 := by decide

#print axioms uniform_actual_order_lower
#print axioms uniform_actual_attained
#print axioms uniform_actual_minimum
#print axioms variable_parameter_savings
#print axioms parameter_small_control
end BlockIsolation

