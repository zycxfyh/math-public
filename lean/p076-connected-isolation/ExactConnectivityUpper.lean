/- Exact uniform graph edge and vertex connectivity upper witnesses.
   Candidate NOT kernel-checked. Every listed cut is an actual native edge
   deletion or vertex-deletion witness, not just a capacity parameter. -/
import ExactConnectivityLower
set_option autoImplicit false
namespace BlockIsolation
open Finset SimpleGraph
open scoped ENat
variable {q t s k:ℕ}

noncomputable local instance (v : V q t s k) : Fintype ((graph q t s k).neighborSet v) := Fintype.ofFinite _

/-- Core connector degree: all other global core vertices and the s support
    vertices of its own block. No private vertex is adjacent. -/
theorem connector_neighbors (x:Fin q)(i:Fin t):
    (graph q t s k).neighborFinset (C x i)=(coreSet.erase (C x i))∪supports x:=by
  classical
  ext v
  rw [mem_neighborFinset,Finset.mem_union,Finset.mem_erase,core_mem]
  constructor
  · intro h
    have hv:v≠C x i:=h.ne.symm
    by_cases hc:isC v
    · exact Or.inl ⟨hv,hc⟩
    · obtain hp:=local_of_U hc h.symm
      have hsup:=U_to_C_isS hc (isC_C x i) h.symm
      have hp' : v.1=x := hp
      apply Or.inr
      rw [← hp']
      exact support_mem_of_isS hsup
  · rintro (⟨hne,hc⟩|h)
    · exact adj_C_C (isC_C x i) hc hne.symm
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact adj_C_S x i j

theorem connector_degree (x:Fin q)(i:Fin t):
    (graph q t s k).degree (C x i)=q*t-1+s:=by
  classical
  have hd:Disjoint ((coreSet:Finset (V q t s k)).erase (C x i)) (supports x):=by
    rw [Finset.disjoint_left]
    intro v hv hs
    have hc:=core_mem.mp (Finset.mem_of_mem_erase hv)
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hs
    exact (not_isC_S x j) hc
  rw [← card_neighborFinset_eq_degree,connector_neighbors,Finset.card_union_of_disjoint hd,
    Finset.card_erase_of_mem (core_mem.mpr (isC_C x i)),coreSet_card,supports_card]

theorem edge_not_above_connector_degree (hq:0<q)(ht:0<t)(hk:0<k):
    ¬(graph q t s k).IsEdgeConnected ((q*t-1+s+1:ℕ):ℕ∞):=by
  let x:Fin q:=⟨0,hq⟩
  let u:V q t s k:=C x ⟨0,ht⟩
  letI:Nontrivial (V q t s k):=⟨⟨u,Q x ⟨0,hk⟩,by simp [u,C,Q]⟩⟩
  intro h
  have hh:=IsEdgeConnected.le_degree (u:=u) h
  change ((q*t-1+s+1:ℕ):ℕ∞)≤((graph q t s k).degree (C x ⟨0,ht⟩):ℕ∞) at hh
  rw [connector_degree] at hh
  have hbad:q*t-1+s+1≤q*t-1+s:=by exact_mod_cast hh
  omega

def wholeBlockCut (x:Fin q):Finset (Sym2 (V q t s k)):=
  crossPairs (groupC x) (coreSet \ groupC x)

theorem wholeBlockCut_card (x:Fin q):
    (wholeBlockCut (t:=t) (s:=s) (k:=k) x).card=t*(q*t-t):=by
  classical
  have hd:Disjoint (groupC (t:=t) (s:=s) (k:=k) x) (coreSet \ groupC x):=by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  rw [wholeBlockCut,crossPairs_card _ _ hd,Finset.card_sdiff_of_subset (groupC_subset_core x),
    groupC_card,coreSet_card]

theorem wholeBlockCut_disconnect (x y:Fin q)(hxy:x≠y)(ht:0<t):
    ¬((graph q t s k).deleteEdges ((wholeBlockCut x:Finset (Sym2 (V q t s k))):Set (Sym2 (V q t s k)))).Preconnected:=by
  classical
  let E: Set (Sym2 (V q t s k)):= (wholeBlockCut x:Finset (Sym2 (V q t s k)))
  intro h
  let P(v:V q t s k):Prop:=v.1=x
  have hp:∀ a b,((graph q t s k).deleteEdges E).Adj a b→P a→P b:=by
    intro a b he ha
    have h0:=deleteEdges_adj.mp he
    by_contra hb
    have hc:isC a∧isC b:=by
      rcases h0.1.2 with h|h
      · exact h
      · exact (hb (h.1.symm.trans ha)).elim
    have hma:a∈groupC x:=(groupC_mem x a).mpr ⟨ha,hc.1⟩
    have hmb:b∈coreSet \ groupC x:=Finset.mem_sdiff.mpr ⟨core_mem.mpr hc.2,
      fun he=>hb ((groupC_mem x b).mp he).1⟩
    apply h0.2
    change s(a,b)∈crossPairs (groupC x) (coreSet \ groupC x)
    rw [crossPairs]
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨hma,hmb⟩,rfl⟩
  have he:=walk_preserves P hp (h (C x ⟨0,ht⟩) (C y ⟨0,ht⟩)) rfl
  exact hxy he.symm

theorem edge_not_above_group_cut (hq:2≤q)(ht:0<t):
    ¬(graph q t s k).IsEdgeConnected ((t*(q*t-t)+1:ℕ):ℕ∞):=by
  let x:Fin q:=⟨0,by omega⟩
  let y:Fin q:=⟨1,by omega⟩
  intro h
  have he:((wholeBlockCut (t:=t) (s:=s) (k:=k) x:Finset (Sym2 (V q t s k))):Set (Sym2 (V q t s k))).encard<
      ((t*(q*t-t)+1:ℕ):ℕ∞):=by
    rw [Set.encard_coe_eq_coe_finsetCard,wholeBlockCut_card]
    exact_mod_cast Nat.lt_succ_self _
  exact wholeBlockCut_disconnect x y (by intro h; have hval:=congrArg Fin.val h; change 0=1 at hval; omega) ht (SimpleGraph.isEdgeConnected_iff.mp h he)

theorem edge_connected_exact (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k):
    (graph q t s k).IsEdgeConnected (exactEdgeCapacity q t s k:ℕ∞)∧
    ¬(graph q t s k).IsEdgeConnected ((exactEdgeCapacity q t s k+1:ℕ):ℕ∞):=by
  refine ⟨edge_connected_exact_lower hq ht hs hk,?_⟩
  have hc:exactEdgeCapacity q t s k=t*s∨exactEdgeCapacity q t s k=k+s-1∨
      exactEdgeCapacity q t s k=q*t-1+s∨exactEdgeCapacity q t s k=t*(q*t-t):=by
    unfold exactEdgeCapacity
    omega
  rcases hc with he|he|he|he
  · rw [he]; exact edge_not_next (by omega) ht hk
  · have hh:=edge_not_above_private_degree (q:=q) (t:=t) (s:=s) (k:=k) (by omega) ht hk
    rw [he,show k+s-1+1=s+k by omega]
    exact hh
  · rw [he]; exact edge_not_above_connector_degree (by omega) ht hk
  · rw [he]; exact edge_not_above_group_cut hq ht

/-- Removing the t connectors of one block disconnects the remaining
    local support/private clique from a different block. q≥2 is essential. -/
theorem groupC_vertex_disconnect (x y:Fin q)(hxy:x≠y)(hk:0<k):
    ¬((graph q t s k).induce {v|v∉groupC x}).Preconnected:=by
  classical
  let A:=groupC (t:=t) (s:=s) (k:=k) x
  let a:{v:V q t s k//v∉A}:=⟨Q x ⟨0,hk⟩,fun h=>not_isC_Q x ⟨0,hk⟩ ((groupC_mem x _).mp h).2⟩
  let b:{v:V q t s k//v∉A}:=⟨Q y ⟨0,hk⟩,fun h=>not_isC_Q y ⟨0,hk⟩ ((groupC_mem x _).mp h).2⟩
  let P(u:{v:V q t s k//v∉A}):Prop:=u.val.1=x
  intro h
  have hp:∀ u v,((graph q t s k).induce {v|v∉A}).Adj u v→P u→P v:=by
    intro u v he hu
    change (graph q t s k).Adj u.val v.val at he
    have hn:¬isC u.val:=fun hh=>u.property ((groupC_mem x u.val).mpr ⟨hu,hh⟩)
    exact (local_of_U hn he).symm.trans hu
  have he:=walk_preserves P hp (h a b) rfl
  exact hxy he.symm

theorem vertex_not_above_group (hq:2≤q)(hk:0<k):
    ¬VertexConnectedAtLeast (graph q t s k) (t+1):=by
  let x:Fin q:=⟨0,by omega⟩
  let y:Fin q:=⟨1,by omega⟩
  intro h
  exact groupC_vertex_disconnect x y (by intro h; have hval:=congrArg Fin.val h; change 0=1 at hval; omega) hk
    (h (groupC x) (by rw [groupC_card]; omega))

theorem vertex_connected_exact (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k):
    VertexConnectedAtLeast (graph q t s k) (min s t)∧
    ¬VertexConnectedAtLeast (graph q t s k) (min s t+1):=by
  refine ⟨vertex_connected (min_le_right _ _) (min_le_left _ _),?_⟩
  by_cases h:s≤t
  · rw [min_eq_left h]; exact vertex_not_next (by omega) ht hk
  · rw [min_eq_right (by omega : t≤s)]; exact vertex_not_above_group hq hk

/-- Exact threshold, not merely a sufficient connectivity construction. -/
theorem edge_connected_iff_capacity (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k)(l:ℕ):
    (graph q t s k).IsEdgeConnected (l:ℕ∞)↔l≤exactEdgeCapacity q t s k:=by
  obtain ⟨hlo,hhi⟩:=edge_connected_exact hq ht hs hk
  constructor
  · intro h
    by_contra hle
    have hsucc:exactEdgeCapacity q t s k+1≤l:=by omega
    apply hhi
    intro u v
    exact (h u v).anti (by exact_mod_cast hsucc)
  · intro hle u v
    exact (hlo u v).anti (by exact_mod_cast hle)

theorem vertex_connected_iff_capacity (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k)(l:ℕ):
    VertexConnectedAtLeast (graph q t s k) l↔l≤min s t:=by
  obtain ⟨hlo,hhi⟩:=vertex_connected_exact hq ht hs hk
  constructor
  · intro h
    by_contra hle
    apply hhi
    intro X hX
    exact h X (by omega)
  · intro hle X hX
    exact hlo X (by omega)

/-- New complete uniform family parameter statement. The exact native
    total-isolation theorem is reused unchanged. -/
theorem simultaneous_exact (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k):
    NativeIsolationExactly (graph q t s k) k (2*q) ∧
    ((graph q t s k).IsEdgeConnected (exactEdgeCapacity q t s k:ℕ∞)∧
      ¬(graph q t s k).IsEdgeConnected ((exactEdgeCapacity q t s k+1:ℕ):ℕ∞)) ∧
    (VertexConnectedAtLeast (graph q t s k) (min s t)∧
      ¬VertexConnectedAtLeast (graph q t s k) (min s t+1)) :=by
  exact ⟨exact_native_isolation ht hs hk,edge_connected_exact hq ht hs hk,
    vertex_connected_exact hq ht hs hk⟩

#print axioms connector_degree
#print axioms wholeBlockCut_disconnect
#print axioms edge_connected_exact
#print axioms vertex_connected_exact
#print axioms edge_connected_iff_capacity
#print axioms vertex_connected_iff_capacity
#print axioms simultaneous_exact
end BlockIsolation
