import ConnectedExtremal
namespace BlockIsolation
open SimpleGraph

/-- No l<=k restriction is needed if we exchange the connector/support sizes
    and choose enough blocks. The edge cut has size l exactly. -/
theorem edge_family_all_l (q k l : ℕ) (hq : l+1≤q) (hk : 3≤k) (hl : 2≤l) :
    (graph q 1 l k).IsEdgeConnected (l : ℕ∞) ∧
    ¬ (graph q 1 l k).IsEdgeConnected ((l+1 : ℕ) : ℕ∞) ∧
    NativeIsolationExactly (graph q 1 l k) k (2*q) ∧
    Fintype.card (V q 1 l k)=q*(k+l+1) := by
  obtain ⟨hc,hn,hi,horder,_⟩ :=
    edge_family_capacity q k 1 l l (by omega) hk (by decide) (by omega) (by omega)
      (by simpa using hq) (by omega) (by simp)
  exact ⟨hc,by simpa using hn,hi,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using horder⟩

/-- Square edge-connectivity allows smaller blocks: when the two clique
    capacities are large enough, l=a^2 and s=t=a attain ratio 2/(k+2a). -/
theorem square_edge_family (q k a : ℕ) (ha : 2≤a) (hq : a+1≤q)
    (hk : 3≤k) (hcap : a*a+1≤k+a) :
    (graph q a a k).IsEdgeConnected ((a*a : ℕ) : ℕ∞) ∧
    ¬(graph q a a k).IsEdgeConnected ((a*a+1 : ℕ) : ℕ∞) ∧
    NativeIsolationExactly (graph q a a k) k (2*q) ∧
    Fintype.card (V q a a k)=q*(k+2*a) := by
  obtain ⟨hc,hn,hi,horder,_⟩ :=
    edge_family_capacity q k a a (a*a) (by omega) hk (by omega) (by omega)
      (by positivity) (by nlinarith) hcap le_rfl
  exact ⟨hc,hn,hi,by rw [horder]; congr 1; omega⟩

theorem square_capacity_minimum_connector_support (a s t : ℕ)
    (hbridge : a*a≤s*t) : 2*a≤s+t := by
  by_contra! h
  have hh : 0≤((s:ℤ)-(t:ℤ))^2 := sq_nonneg _
  have hp : (a:ℤ)*(a:ℤ)≤(s:ℤ)*(t:ℤ) := by exact_mod_cast hbridge
  have h1 : (s:ℤ)+(t:ℤ)<2*(a:ℤ) := by exact_mod_cast h
  have h2 : 0≤(s:ℤ)+(t:ℤ)+2*(a:ℤ) := by positivity
  nlinarith [mul_pos (show 0<2*(a:ℤ)-(s:ℤ)-(t:ℤ) by linarith)
    (show 0<2*(a:ℤ)+(s:ℤ)+(t:ℤ) by omega)]

#print axioms edge_family_all_l
#print axioms square_edge_family
#print axioms square_capacity_minimum_connector_support
end BlockIsolation


