/- Exact uniform P076 edge-connectivity lower bound, candidate only.
   The actual graph and deletion predicates are inherited from the green
   4.38 original modules. Unlike the earlier core clique capacity bound,
   this accounts for all core-group cuts and support-star augmentation. -/
import ExactCutCounting
set_option autoImplicit false
namespace BlockIsolation
open Finset SimpleGraph
open scoped ENat
variable {q t s k:ℕ}

def exactEdgeCapacity (q t s k:ℕ):ℕ:=
  min (t*s) (min (k+s-1) (min (q*t-1+s) (t*(q*t-t))))

theorem capacity_bridge : exactEdgeCapacity q t s k≤t*s:=by
  unfold exactEdgeCapacity; omega

theorem capacity_private : exactEdgeCapacity q t s k≤k+s-1:=by
  unfold exactEdgeCapacity; omega

theorem capacity_connector : exactEdgeCapacity q t s k≤q*t-1+s:=by
  unfold exactEdgeCapacity; omega

theorem capacity_group : exactEdgeCapacity q t s k≤t*(q*t-t):=by
  unfold exactEdgeCapacity; omega

/-- All connectors remain mutually reachable after fewer than the candidate
    capacity erased edges. The previous clique lemma suffices for all
    constituent support/private cliques. -/
theorem core_reachable_exact (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k)
    (E:Set (Sym2 (V q t s k)))
    (hE:E.encard<(exactEdgeCapacity q t s k:ℕ∞))
    {u v:V q t s k}(hu:isC u)(hv:isC v):
    ((graph q t s k).deleteEdges E).Reachable u v:=by
  classical
  by_contra hn
  let H:SimpleGraph (V q t s k):=(graph q t s k).deleteEdges E
  let P(a:V q t s k):Prop:=H.Reachable u a
  let A:=coreSet.filter P
  let B:=coreSet.filter (fun a=>¬P a)
  have hnu:P u:=.rfl
  have hnv:¬P v:=hn
  have hAu:u∈A:=Finset.mem_filter.mpr ⟨core_mem.mpr hu,hnu⟩
  have hBv:v∈B:=Finset.mem_filter.mpr ⟨core_mem.mpr hv,hnv⟩
  have hApos:0<A.card:=Finset.card_pos.mpr ⟨u,hAu⟩
  have hBpos:0<B.card:=Finset.card_pos.mpr ⟨v,hBv⟩
  have hsum:A.card+B.card=q*t:=core_partition P
  have hd:Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro x ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  let F:=crossPairs A B
  have hFcard:F.card=A.card*B.card:=crossPairs_card A B hd
  have hFsub:(F:Set (Sym2 (V q t s k)))⊆E:=core_cross_deleted E u P (fun _=>Iff.rfl)
  have hminF:q*t-1≤F.card:=by
    rw [hFcard]
    rw [← hsum]; simpa only [one_mul] using cross_product_lower A.card B.card 1 hApos hBpos
  by_cases hsplit:∃ x:Fin q,∃ i j:Fin t,P (C x i)∧¬P (C x j)
  · obtain ⟨x,i,j,hi,hj⟩:=hsplit
    have hl (a b:Fin s):H.Reachable (S x a) (S x b):=
      clique_reach_after_delete (local_clique x) (exactEdgeCapacity q t s k)
        (by rw [localU_card]; have hb:=capacity_private (q:=q) (t:=t) (s:=s) (k:=k); omega)
        E hE ((local_mem x).mpr ⟨rfl,not_isC_S _ _⟩) ((local_mem x).mpr ⟨rfl,not_isC_S _ _⟩)
    let a0:Fin s:=⟨0,hs⟩
    have hstar:∃ c:Fin t,(supportStar (k:=k) (s:=s) x c:Set (Sym2 (V q t s k)))⊆E:=by
      by_cases h0:P (S x a0)
      · refine ⟨j,?_⟩
        intro e he
        obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp he
        have hP:P (S x a):=h0.trans (hl a0 a)
        rw [Sym2.eq_swap]
        exact cross_deleted E u (S x a) (C x j) hP hj (adj_C_S _ _ _).symm
      · refine ⟨i,?_⟩
        intro e he
        obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp he
        have hNP:¬P (S x a):=fun ha=>h0 (ha.trans (hl a a0))
        exact cross_deleted E u (C x i) (S x a) hi hNP (adj_C_S _ _ _)
    obtain ⟨c,hc⟩:=hstar
    let T:=supportStar (k:=k) (s:=s) x c
    have hdis:Disjoint F T:=
      supportStar_disjoint_core A B
        (fun a ha=>core_mem.mp (Finset.mem_filter.mp ha).1)
        (fun b hb=>core_mem.mp (Finset.mem_filter.mp hb).1) x c
    have hcomb:((F∪T:Finset (Sym2 (V q t s k))):Set (Sym2 (V q t s k)))⊆E:=by
      intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact hFsub ha
      · exact hc ha
    have hcard:(F∪T).card=F.card+s:=by rw [Finset.card_union_of_disjoint hdis,supportStar_card]
    have hge:exactEdgeCapacity q t s k≤(F∪T).card:=by
      rw [hcard]
      have hcap:=capacity_connector (q:=q) (t:=t) (s:=s) (k:=k)
      omega
    exact (not_lt_of_ge ((show (exactEdgeCapacity q t s k:ℕ∞)≤((F∪T).card:ℕ∞) by
      exact_mod_cast hge).trans (finset_card_le_erased E (F∪T) hcomb))) hE
  · have haGroup (a:V q t s k)(ha:isC a)(hpa:P a):
        groupC a.1⊆A:=by
      intro w hw
      obtain ⟨hfirst,hc⟩:=(groupC_mem a.1 w).mp hw
      have hp:P w:=by
        by_contra hnot
        obtain ⟨wq,wi⟩:=w
        obtain ⟨aq,ai⟩:=a
        change wq=aq at hfirst
        subst wq
        rcases ai with ai|ai
        · rcases wi with wi|wi
          · exact hsplit ⟨aq,ai,wi,hpa,hnot⟩
          · exact False.elim hc
        · exact False.elim ha
      exact Finset.mem_filter.mpr ⟨core_mem.mpr hc,hp⟩
    have hbGroup (a:V q t s k)(ha:isC a)(hna:¬P a):
        groupC a.1⊆B:=by
      intro w hw
      obtain ⟨hfirst,hc⟩:=(groupC_mem a.1 w).mp hw
      have hnp:¬P w:=by
        intro hp
        obtain ⟨wq,wi⟩:=w
        obtain ⟨aq,ai⟩:=a
        change wq=aq at hfirst
        subst wq
        rcases ai with ai|ai
        · rcases wi with wi|wi
          · exact hsplit ⟨aq,wi,ai,hp,hna⟩
          · exact False.elim hc
        · exact False.elim ha
      exact Finset.mem_filter.mpr ⟨core_mem.mpr hc,hnp⟩
    have htA:t≤A.card:=by
      have he:=Finset.card_le_card (haGroup u hu hnu)
      rw [groupC_card] at he
      exact he
    have htB:t≤B.card:=by
      have he:=Finset.card_le_card (hbGroup v hv hnv)
      rw [groupC_card] at he
      exact he
    have hge:exactEdgeCapacity q t s k≤F.card:=by
      rw [hFcard]
      have hcap:=capacity_group (q:=q) (t:=t) (s:=s) (k:=k)
      exact hcap.trans (by rw [← hsum]; exact cross_product_lower A.card B.card t htA htB)
    exact (not_lt_of_ge ((show (exactEdgeCapacity q t s k:ℕ∞)≤(F.card:ℕ∞) by
      exact_mod_cast hge).trans (finset_card_le_erased E F hFsub))) hE

theorem edge_connected_exact_lower (hq:2≤q)(ht:0<t)(hs:0<s)(hk:0<k):
    (graph q t s k).IsEdgeConnected (exactEdgeCapacity q t s k:ℕ∞):=by
  classical
  apply SimpleGraph.isEdgeConnected_iff.mpr
  intro E hE
  let H:SimpleGraph (V q t s k):=(graph q t s k).deleteEdges E
  have toC (u:V q t s k):∃ v,isC v∧H.Reachable u v:=by
    by_cases hc:isC u
    · exact ⟨u,hc,.rfl⟩
    · obtain ⟨i,j,hij⟩:=bridge_survives u.1 E (exactEdgeCapacity q t s k) hE capacity_bridge
      have h1:H.Reachable u (S u.1 j):=
        clique_reach_after_delete (local_clique u.1) (exactEdgeCapacity q t s k)
          (by rw [localU_card]; have hb:=capacity_private (q:=q) (t:=t) (s:=s) (k:=k); omega)
          E hE ((local_mem u.1).mpr ⟨rfl,hc⟩) ((local_mem u.1).mpr ⟨rfl,not_isC_S _ _⟩)
      have h2:H.Adj (C u.1 i) (S u.1 j):=deleteEdges_adj.mpr ⟨adj_C_S _ _ _,hij⟩
      exact ⟨C u.1 i,isC_C _ _,h1.trans h2.reachable.symm⟩
  intro a b
  obtain ⟨u,hu,ha⟩:=toC a
  obtain ⟨v,hv,hb⟩:=toC b
  exact ha.trans ((core_reachable_exact hq ht hs hk E hE hu hv).trans hb.symm)

#print axioms core_reachable_exact
#print axioms edge_connected_exact_lower
end BlockIsolation
