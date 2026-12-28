import VariableIsolationVertex
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat
variable {q : ℕ} {t s k : Fin q→ℕ} {l:ℕ}

def CutConstraints (t s k : Fin q→ℕ) (l:ℕ):Prop:=∀ x,
  l≤t x*s x ∧ l≤k x+s x-1 ∧ l≤(∑ j,t j)-1+s x ∧ l≤t x*((∑ j,t j)-t x)

theorem groupC_sub_core (x:Fin q):groupC (t:=t) (s:=s) (k:=k) x⊆coreSet:=by
  intro a ha
  exact core_mem.mpr ((groupC_mem x a).mp ha).2

theorem group_support_disjoint (x:Fin q):
    Disjoint (groupC (t:=t) (s:=s) (k:=k) x) (supports x):=by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hb
  exact not_isC_S _ _ ((groupC_mem _ _).mp ha).2

theorem bridge_survives (x:Fin q)(E:Set (Sym2 (V t s k)))
    (hE:E.encard<(l:ℕ∞))(hb:l≤t x*s x):∃ i:Fin (t x),∃ j:Fin (s x),s(C x i,S x j)∉E:=by
  classical
  by_contra! h
  let F:=BlockIsolation.crossPairs (groupC (t:=t) (s:=s) (k:=k) x) (supports x)
  have hcard:F.card=t x*s x:=by
    rw [BlockIsolation.crossPairs_card _ _ (group_support_disjoint x),groupC_card,supports_card]
  have hsub:(F:Set (Sym2 (V t s k)))⊆E:=by
    intro a ha
    change a∈BlockIsolation.crossPairs (groupC x) (supports x) at ha
    rw [BlockIsolation.crossPairs] at ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨hC,hS⟩:=Finset.mem_product.mp hp
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hC
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hS
    rw [←hi,←hj]
    exact h i j
  rw [←hcard] at hb
  exact (not_lt_of_ge ((show (l:ℕ∞)≤(F.card:ℕ∞) by exact_mod_cast hb).trans
    (BlockIsolation.finset_card_le_erased E F hsub))) hE

theorem core_partition (P:V t s k→Prop)[DecidablePred P]:
    (coreSet.filter P).card+(coreSet.filter fun v=>¬P v).card=∑ j,t j:=by
  classical
  have hd:Disjoint (coreSet.filter P) (coreSet.filter fun v=>¬P v):=by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hu:coreSet.filter P∪coreSet.filter (fun v=>¬P v)=coreSet:=by
    ext a; simp; tauto
  rw [←Finset.card_union_of_disjoint hd,hu,coreSet_card]

theorem core_cross_subset (E:Set (Sym2 (V t s k)))(u:V t s k)(P:V t s k→Prop)[DecidablePred P]
    (hp:∀ v,P v↔((graph t s k).deleteEdges E).Reachable u v):
    (BlockIsolation.crossPairs (coreSet.filter P) (coreSet.filter fun a=>¬P a):Set (Sym2 (V t s k)))⊆E:=by
  apply BlockIsolation.crossPairs_subset (u:=u)
  · intro a ha; exact (hp a).mp (Finset.mem_filter.mp ha).2
  · intro b hb h; exact (Finset.mem_filter.mp hb).2 ((hp b).mpr h)
  · intro a ha b hb
    exact adj_C_C (core_mem.mp (Finset.mem_filter.mp ha).1) (core_mem.mp (Finset.mem_filter.mp hb).1)
      (fun he=>(Finset.mem_filter.mp hb).2 (he ▸ (Finset.mem_filter.mp ha).2))

def supportStar (x:Fin q)(i:Fin (t x)):Finset (Sym2 (V t s k)):=
  Finset.univ.image (fun j:Fin (s x)=>s(C x i,S x j))

theorem supportStar_card (x:Fin q)(i:Fin (t x)):(supportStar (s:=s) (k:=k) x i).card=s x:=by
  rw [supportStar,Finset.card_image_of_injective]
  · simp
  · intro a b he
    rcases Sym2.eq_iff.mp he with h|h
    · simpa [S] using h.2
    · exact ((not_isC_S _ _) (h.1 ▸ isC_C _ _)).elim

theorem star_disjoint_core (A B:Finset (V t s k))(hA:∀ v∈A,isC v)(hB:∀ v∈B,isC v)
    (x:Fin q)(i:Fin (t x)):Disjoint (BlockIsolation.crossPairs A B) (supportStar x i):=by
  classical
  rw [Finset.disjoint_left]
  intro e he hs
  rw [BlockIsolation.crossPairs] at he
  rw [supportStar] at hs
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨j,_,hEq⟩:=Finset.mem_image.mp hs
  obtain ⟨ha,hb⟩:=Finset.mem_product.mp hp
  rcases Sym2.eq_iff.mp hEq with h|h
  · exact (not_isC_S _ _) (h.2.symm ▸ hB _ hb)
  · exact (not_isC_S _ _) (h.2.symm ▸ hA _ ha)

/-- Actual core reachability. A split group forces a disjoint support star;
otherwise either side contains a complete connector group, and selecting a
group on the smaller side gives the heterogeneous product bound. -/
theorem core_reach (hs:∀ x,0<s x)(hcap:CutConstraints t s k l)
    (E:Set (Sym2 (V t s k)))(hE:E.encard<(l:ℕ∞))
    {u v:V t s k}(hu:isC u)(hv:isC v):
    ((graph t s k).deleteEdges E).Reachable u v:=by
  classical
  by_contra hn
  let H:SimpleGraph (V t s k):=(graph t s k).deleteEdges E
  let P(a:V t s k):Prop:=H.Reachable u a
  let A:=coreSet.filter P
  let B:=coreSet.filter (fun a=>¬P a)
  have hnu:P u:=.rfl
  have hnv:¬P v:=hn
  have hAu:u∈A:=Finset.mem_filter.mpr ⟨core_mem.mpr hu,hnu⟩
  have hBv:v∈B:=Finset.mem_filter.mpr ⟨core_mem.mpr hv,hnv⟩
  have hApos:0<A.card:=Finset.card_pos.mpr ⟨u,hAu⟩
  have hBpos:0<B.card:=Finset.card_pos.mpr ⟨v,hBv⟩
  have hsum:A.card+B.card=∑ j,t j:=core_partition P
  have hd:Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  let F:=BlockIsolation.crossPairs A B
  have hFcard:F.card=A.card*B.card:=BlockIsolation.crossPairs_card A B hd
  have hFsub:(F:Set (Sym2 (V t s k)))⊆E:=core_cross_subset E u P (fun _=>Iff.rfl)
  have hminF:(∑ j,t j)-1≤F.card:=by
    rw [hFcard,←hsum]
    simpa only [one_mul] using BlockIsolation.cross_product_lower A.card B.card 1 hApos hBpos
  by_cases hsplit:∃ x:Fin q,∃ i j:Fin (t x),P (C x i) ∧ ¬P (C x j)
  · obtain ⟨x,i,j,hi,hj⟩:=hsplit
    have hl(a b:Fin (s x)):H.Reachable (S x a) (S x b):=
      BlockIsolation.clique_reach_after_delete (local_clique x) l
        (by rw [localU_card]; have hb:=(hcap x).2.1; have hpos:=hs x; omega)
        E hE ((local_mem x).mpr ⟨rfl,not_isC_S _ _⟩) ((local_mem x).mpr ⟨rfl,not_isC_S _ _⟩)
    let a0:Fin (s x):=⟨0,hs x⟩
    have hstar:∃ c:Fin (t x),(supportStar (k:=k) (s:=s) x c:Set (Sym2 (V t s k)))⊆E:=by
      by_cases h0:P (S x a0)
      · refine ⟨j,?_⟩
        intro e he
        obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp he
        have hP:P (S x a):=h0.trans (hl a0 a)
        rw [Sym2.eq_swap]
        exact BlockIsolation.cross_deleted E u (S x a) (C x j) hP hj (adj_C_S _ _ _).symm
      · refine ⟨i,?_⟩
        intro e he
        obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp he
        have hNP:¬P (S x a):=fun ha=>h0 (ha.trans (hl a a0))
        exact BlockIsolation.cross_deleted E u (C x i) (S x a) hi hNP (adj_C_S _ _ _)
    obtain ⟨c,hc⟩:=hstar
    let T:=supportStar (k:=k) (s:=s) x c
    have hdis:Disjoint F T:=star_disjoint_core A B
      (fun a ha=>core_mem.mp (Finset.mem_filter.mp ha).1)
      (fun b hb=>core_mem.mp (Finset.mem_filter.mp hb).1) x c
    have hcomb:((F∪T:Finset (Sym2 (V t s k))):Set (Sym2 (V t s k)))⊆E:=by
      intro a ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact hFsub ha
      · exact hc ha
    have hcard:(F∪T).card=F.card+s x:=by rw [Finset.card_union_of_disjoint hdis,supportStar_card]
    have hge:l≤(F∪T).card:=by
      rw [hcard]
      have hh:=(hcap x).2.2.1
      omega
    exact (not_lt_of_ge ((show (l:ℕ∞)≤((F∪T).card:ℕ∞) by exact_mod_cast hge).trans
      (BlockIsolation.finset_card_le_erased E _ hcomb))) hE
  · have haGroup (a:V t s k)(ha:isC a)(hpa:P a):groupC a.1⊆A:=by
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
    have hbGroup (a:V t s k)(ha:isC a)(hna:¬P a):groupC a.1⊆B:=by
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
    have htA:t u.1≤A.card:=by
      have he:=Finset.card_le_card (haGroup u hu hnu)
      rw [groupC_card] at he
      exact he
    have htB:t v.1≤B.card:=by
      have he:=Finset.card_le_card (hbGroup v hv hnv)
      rw [groupC_card] at he
      exact he
    have hge:l≤F.card:=by
      rw [hFcard]
      by_cases hAB:A.card≤B.card
      · have hh:=(hcap u.1).2.2.2
        exact hh.trans (by rw [←hsum]; exact BlockIsolation.cross_product_lower A.card B.card _ htA (htA.trans hAB))
      · have hh:=(hcap v.1).2.2.2
        exact hh.trans (by rw [←hsum]; exact BlockIsolation.cross_product_lower A.card B.card _ (htB.trans (by omega)) htB)
    exact (not_lt_of_ge ((show (l:ℕ∞)≤(F.card:ℕ∞) by exact_mod_cast hge).trans
      (BlockIsolation.finset_card_le_erased E F hFsub))) hE

theorem edge_lower (hs:∀ x,0<s x)(hcap:CutConstraints t s k l):
    (graph t s k).IsEdgeConnected (l:ℕ∞):=by
  classical
  apply SimpleGraph.isEdgeConnected_iff.mpr
  intro E hE
  let H:SimpleGraph (V t s k):=(graph t s k).deleteEdges E
  have toC(u:V t s k):∃ v,isC v∧H.Reachable u v:=by
    by_cases hc:isC u
    · exact ⟨u,hc,.rfl⟩
    · obtain ⟨i,j,hij⟩:=bridge_survives u.1 E hE (hcap u.1).1
      have h1:H.Reachable u (S u.1 j):=
        BlockIsolation.clique_reach_after_delete (local_clique u.1) l
          (by rw [localU_card]; have hb:=(hcap u.1).2.1; have hp:=hs u.1; omega)
          E hE ((local_mem u.1).mpr ⟨rfl,hc⟩) ((local_mem u.1).mpr ⟨rfl,not_isC_S _ _⟩)
      have h2:H.Adj (C u.1 i) (S u.1 j):=deleteEdges_adj.mpr ⟨adj_C_S _ _ _,hij⟩
      exact ⟨C u.1 i,isC_C _ _,h1.trans h2.reachable.symm⟩
  intro a b
  obtain ⟨ac,ha,hra⟩:=toC a
  obtain ⟨bc,hb,hrb⟩:=toC b
  exact hra.trans ((core_reach hs hcap E hE ha hb).trans hrb.symm)

#print axioms bridge_survives
#print axioms core_reach
#print axioms edge_lower
end BlockIsolation.Variable

