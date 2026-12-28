import OptimizedFamily
namespace BlockIsolation
open SimpleGraph Finset
variable {q t s k : ℕ}

/-- At a private vertex the neighborhood is exactly its own support/private
    clique, minus itself. This gives another exact edge obstruction. -/
theorem edge_not_above_private_degree (hq : 0<q) (ht : 0<t) (hk : 0<k) :
    ¬(graph q t s k).IsEdgeConnected ((s+k : ℕ) : ℕ∞) := by
  classical
  let x : Fin q := ⟨0,hq⟩
  let i : Fin k := ⟨0,hk⟩
  let u : V q t s k := Q x i
  letI : Nontrivial (V q t s k) := ⟨⟨u,C x ⟨0,ht⟩,by simp [u,Q,C]⟩⟩
  have hmem : u∈localU x := (local_mem x).mpr ⟨rfl,not_isC_Q _ _⟩
  have he : (graph q t s k).neighborFinset u = (localU x).erase u := by
    ext v
    rw [mem_neighborFinset,Finset.mem_erase,local_mem]
    constructor
    · intro h
      exact ⟨h.ne.symm,private_adj_U x i h⟩
    · rintro ⟨hne,hx,hv⟩
      exact adj_U_U (not_isC_Q _ _) hv hx.symm hne.symm
  have hd : (graph q t s k).degree u = s+k-1 := by
    rw [← card_neighborFinset_eq_degree,he,Finset.card_erase_of_mem hmem,localU_card]
  intro h
  have hh := IsEdgeConnected.le_degree (u:=u) h
  rw [hd] at hh
  have hn : s+k≤s+k-1 := by exact_mod_cast hh
  omega

/-- When l is large relative to k, the private-degree capacity rather
    than the bridge product fixes exact connectivity. Denominator l+3. -/
theorem large_connectivity_family (q k l : ℕ) (hk : 3≤k)
    (hl : 2*k≤l+2) (hq : l+1≤2*q) (hq2 : 2≤q) :
    (graph q 2 (l+1-k) k).IsEdgeConnected (l : ℕ∞) ∧
    ¬ (graph q 2 (l+1-k) k).IsEdgeConnected ((l+1 : ℕ) : ℕ∞) ∧
    NativeIsolationExactly (graph q 2 (l+1-k) k) k (2*q) ∧
    Fintype.card (V q 2 (l+1-k) k)=q*(l+3) := by
  have hs : 0<l+1-k := by omega
  have hsum : k+(l+1-k)=l+1 := by omega
  obtain ⟨hc,_,hi,horder,_⟩ :=
    edge_family_capacity q k 2 (l+1-k) l hq2 hk (by decide) hs
      (by omega) (by simpa [Nat.mul_comm] using hq) (by omega) (by omega)
  refine ⟨hc,?_,hi,?_⟩
  · have hh : ¬(graph q 2 (l+1-k) k).IsEdgeConnected ((l+1-k+k : ℕ) : ℕ∞) :=
      (edge_not_above_private_degree (q:=q) (t:=2) (s:=l+1-k) (k:=k) (by omega) (by decide) (by omega))
    rw [show l+1-k+k=l+1 by omega] at hh; exact hh
  · rw [horder]; congr 1; omega

#print axioms edge_not_above_private_degree
#print axioms large_connectivity_family
end BlockIsolation


