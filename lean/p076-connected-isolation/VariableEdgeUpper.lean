import VariableEdgeLower
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat
variable {q : ℕ} {t s k : Fin q→ℕ} {l:ℕ}

noncomputable local instance (v:V t s k):Fintype ((graph t s k).neighborSet v):=Fintype.ofFinite _

theorem edge_cut_bound {α:Type*} (G:SimpleGraph α)(F:Finset (Sym2 α))
    (hdisc:¬(G.deleteEdges (F:Set (Sym2 α))).Preconnected)
    (he:G.IsEdgeConnected (l:ℕ∞)):l≤F.card:=by
  by_contra hn
  have hlt:F.card<l:=by omega
  have henc:(F:Set (Sym2 α)).encard<(l:ℕ∞):=by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hlt
  exact hdisc (SimpleGraph.isEdgeConnected_iff.mp he henc)

def bridgeCut(x:Fin q):Finset (Sym2 (V t s k)):=
  BlockIsolation.crossPairs (groupC x) (supports x)

theorem bridgeCut_card(x:Fin q):(bridgeCut (t:=t) (s:=s) (k:=k) x).card=t x*s x:=by
  rw [bridgeCut,BlockIsolation.crossPairs_card _ _ (group_support_disjoint x),groupC_card,supports_card]

theorem bridge_disconnect(x:Fin q)(ht:0<t x)(hk:0<k x):
    ¬((graph t s k).deleteEdges ((bridgeCut x:Finset (Sym2 (V t s k))):Set (Sym2 (V t s k)))).Preconnected:=by
  let E:Set (Sym2 (V t s k)):=(bridgeCut x:Finset (Sym2 (V t s k)))
  let P(a:V t s k):Prop:=a.1=x∧¬isC a
  intro h
  have hp:∀ a b,((graph t s k).deleteEdges E).Adj a b→P a→P b:=by
    intro a b he ha
    have he':=deleteEdges_adj.mp he
    have hbx:b.1=x:=(local_of_U ha.2 he'.1).symm.trans ha.1
    refine ⟨hbx,?_⟩
    intro hb
    have hs:=U_to_C_isS ha.2 hb he'.1
    have hia:a∈supports x:=(supports_mem x a).mpr ⟨ha.1,hs⟩
    have hib:b∈groupC x:=(groupC_mem x b).mpr ⟨hbx,hb⟩
    apply he'.2
    change s(a,b)∈BlockIsolation.crossPairs (groupC x) (supports x)
    rw [Sym2.eq_swap,BlockIsolation.crossPairs]
    exact Finset.mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨hib,hia⟩,rfl⟩
  have hh:=BlockIsolation.walk_preserves P hp (h (Q x ⟨0,hk⟩) (C x ⟨0,ht⟩)) ⟨rfl,not_isC_Q _ _⟩
  exact hh.2 (isC_C _ _)

theorem private_degree(x:Fin q)(i:Fin (k x)):
    (graph t s k).degree (Q x i)=k x+s x-1:=by
  classical
  let u:V t s k:=Q x i
  have hmem:u∈localU x:=(local_mem x).mpr ⟨rfl,not_isC_Q _ _⟩
  have he:(graph t s k).neighborFinset u=(localU x).erase u:=by
    ext v
    rw [mem_neighborFinset,Finset.mem_erase,local_mem]
    constructor
    · intro h; exact ⟨h.ne.symm,private_adj_U x i h⟩
    · rintro ⟨hne,hx,hv⟩
      exact adj_U_U (not_isC_Q _ _) hv hx.symm hne.symm
  change (graph t s k).degree u=_
  rw [←card_neighborFinset_eq_degree,he,Finset.card_erase_of_mem hmem,localU_card]
  omega

theorem connector_neighbors(x:Fin q)(i:Fin (t x)):
    (graph t s k).neighborFinset (C x i)=(coreSet.erase (C x i))∪supports x:=by
  classical
  ext v
  rw [mem_neighborFinset,Finset.mem_union,Finset.mem_erase,core_mem]
  constructor
  · intro h
    have hv:v≠C x i:=h.ne.symm
    by_cases hc:isC v
    · exact Or.inl ⟨hv,hc⟩
    · exact Or.inr ((supports_mem x v).mpr ⟨local_of_U hc h.symm,U_to_C_isS hc (isC_C _ _) h.symm⟩)
  · rintro (⟨hne,hc⟩|h)
    · exact adj_C_C (isC_C _ _) hc hne.symm
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact adj_C_S x i j

theorem connector_degree(x:Fin q)(i:Fin (t x)):
    (graph t s k).degree (C x i)=(∑ j,t j)-1+s x:=by
  classical
  have hd:Disjoint ((coreSet:Finset (V t s k)).erase (C x i)) (supports x):=by
    rw [Finset.disjoint_left]
    intro a ha hb
    have hc:=core_mem.mp (Finset.mem_of_mem_erase ha)
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
    exact (not_isC_S _ _) hc
  rw [←card_neighborFinset_eq_degree,connector_neighbors,Finset.card_union_of_disjoint hd,
    Finset.card_erase_of_mem (core_mem.mpr (isC_C x i)),coreSet_card,supports_card]

def groupCut(x:Fin q):Finset (Sym2 (V t s k)):=
  BlockIsolation.crossPairs (groupC x) (coreSet \ groupC x)

theorem groupCut_card(x:Fin q):(groupCut (t:=t) (s:=s) (k:=k) x).card=t x*((∑ j,t j)-t x):=by
  classical
  have hd:Disjoint (groupC (t:=t) (s:=s) (k:=k) x) (coreSet \ groupC x):=by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 ha
  rw [groupCut,BlockIsolation.crossPairs_card _ _ hd,Finset.card_sdiff_of_subset (groupC_sub_core x),
    groupC_card,coreSet_card]

theorem group_disconnect(x y:Fin q)(hxy:x≠y)(htx:0<t x)(hty:0<t y):
    ¬((graph t s k).deleteEdges ((groupCut x:Finset (Sym2 (V t s k))):Set (Sym2 (V t s k)))).Preconnected:=by
  classical
  let E:Set (Sym2 (V t s k)):=(groupCut x:Finset (Sym2 (V t s k)))
  let P(a:V t s k):Prop:=a.1=x
  intro h
  have hp:∀ a b,((graph t s k).deleteEdges E).Adj a b→P a→P b:=by
    intro a b he ha
    have h0:=deleteEdges_adj.mp he
    by_contra hb
    have hc:isC a∧isC b:=by
      rcases h0.1.2 with h|h
      · exact h
      · exact (hb (h.1.symm.trans ha)).elim
    have hma:a∈groupC x:=(groupC_mem x a).mpr ⟨ha,hc.1⟩
    have hmb:b∈coreSet \ groupC x:=Finset.mem_sdiff.mpr ⟨core_mem.mpr hc.2,fun he=>hb ((groupC_mem x b).mp he).1⟩
    apply h0.2
    change s(a,b)∈BlockIsolation.crossPairs (groupC x) (coreSet \ groupC x)
    rw [BlockIsolation.crossPairs]
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨hma,hmb⟩,rfl⟩
  have he:=BlockIsolation.walk_preserves P hp (h (C x ⟨0,htx⟩) (C y ⟨0,hty⟩)) rfl
  exact hxy he.symm

theorem edge_iff (hq:2≤q)(ht:∀ x,0<t x)(hs:∀ x,0<s x)(hk:∀ x,0<k x):
    (graph t s k).IsEdgeConnected (l:ℕ∞)↔CutConstraints t s k l:=by
  constructor
  · intro he x
    let u:V t s k:=Q x ⟨0,hk x⟩
    let v:V t s k:=C x ⟨0,ht x⟩
    letI:Nontrivial (V t s k):=⟨⟨u,v,by simp [u,v,Q,C]⟩⟩
    obtain ⟨y,hxy⟩:=other_group hq x
    refine ⟨?_,?_,?_,?_⟩
    · rw [←bridgeCut_card (k:=k) (s:=s) (t:=t) x]
      exact edge_cut_bound _ _ (bridge_disconnect x (ht x) (hk x)) he
    · have h:=IsEdgeConnected.le_degree (u:=u) he
      change (l:ℕ∞)≤((graph t s k).degree (Q x ⟨0,hk x⟩):ℕ∞) at h
      rw [private_degree] at h
      exact_mod_cast h
    · have h:=IsEdgeConnected.le_degree (u:=v) he
      change (l:ℕ∞)≤((graph t s k).degree (C x ⟨0,ht x⟩):ℕ∞) at h
      rw [connector_degree] at h
      exact_mod_cast h
    · rw [←groupCut_card (s:=s) (k:=k) (t:=t) x]
      exact edge_cut_bound _ _ (group_disconnect x y hxy (ht x) (ht y)) he
  · exact edge_lower hs

#print axioms bridge_disconnect
#print axioms private_degree
#print axioms connector_degree
#print axioms group_disconnect
#print axioms edge_iff
end BlockIsolation.Variable

