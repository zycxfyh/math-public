import LovaszElevenMasks
namespace LovaszMin.ElevenFiniteSemantics
open ElevenCount ElevenParity ElevenNormalized ElevenMasks BasisCatalog FourSmallGeneral

def edgesFrom (s p c:Bool)(m:Nat) : List Edge := readMask m (groupEdges s p c)
def concrete (s p:Bool)(a b:Nat) : Graph 11 := graph s (edgesFrom s p false a ++ edgesFrom s p true b)
def groupGraph (s p c:Bool)(m:Nat) : Graph 11 := graph s (edgesFrom s p c m)
def groupLow (s p c:Bool)(m:Nat) : Nat :=
  let G:=groupGraph s p c m
  (groupVertices s p c).countP (fun v=>decide (v≠root s true∧v≠root s false∧degree G v=2))
def groupOK (s p c:Bool)(m:Nat) : Bool :=
  let G:=groupGraph s p c m
  (groupVertices s p c).all (fun v=>decide (2≤degree G v)) && decide (groupLow s p c m≤2)
def groupCount (s p c:Bool)(m:Nat) : Nat := (edgesFrom s p c m).length
def baseCount (s:Bool) : Nat := if s then 9 else 10

theorem graph_adj_exact {s:Bool}{es:List Edge}{u v:W} :
    (graph s es).adj u v=true ↔ u≠v∧(baseB s u v=true∨ (u,v)∈es∨(v,u)∈es) := by
  simp only [graph,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,List.any_eq_true]
  constructor
  · rintro ⟨hn,h|h⟩
    · exact ⟨hn,Or.inl h⟩
    · obtain ⟨⟨a,b⟩,hm,hp⟩:=h
      simp only [adjacentPair,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hp
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,Or.inr (Or.inl hm)⟩
      · exact ⟨hn,Or.inr (Or.inr hm)⟩
  · rintro ⟨hn,h|h|h⟩
    · exact ⟨hn,Or.inl h⟩
    · exact ⟨hn,Or.inr ⟨(u,v),h,by simp [adjacentPair]⟩⟩
    · exact ⟨hn,Or.inr ⟨(v,u),h,by simp [adjacentPair]⟩⟩

theorem readMask_sublist (m:Nat)(es:List Edge) : List.Sublist (readMask m es) es := by
  unfold readMask
  have h:List.Sublist ((es.zipIdx.filter (fun x=>m.testBit x.2)).map Prod.fst) (es.zipIdx.map Prod.fst):=List.Sublist.map _ List.filter_sublist
  simpa [List.zipIdx_map_fst] using h

theorem edgesFrom_order {s p c:Bool}{m:Nat}{a b:W}(h:(a,b)∈edgesFrom s p c m) :
    a<b ∧ color s p a=c∧color s p b=c∧baseB s a b=false := by
  have he: (a,b)∈groupEdges s p c:=(readMask_sublist m _).subset h
  have ho: a<b:=(groups_order s p c).2 _ he
  exact ⟨ho,(groups_exact s p c a b ho).mp he⟩

theorem edgesFrom_actual {G:Graph 11}{s p c:Bool}{a b:W} :
    (a,b)∈edgesFrom s p c (groupMask G s p c) ↔
      a<b∧color s p a=c∧color s p b=c∧baseB s a b=false∧G.adj a b=true := by
  dsimp [edgesFrom,groupMask]
  rw [readMask_encode]
  constructor
  · rintro ⟨he,hg⟩
    have ho: a<b:=(groups_order s p c).2 _ he
    obtain ⟨hA,hB,hC⟩:=(groups_exact s p c a b ho).mp he
    exact ⟨ho,hA,hB,hC,hg⟩
  · rintro ⟨ho,hA,hB,hC,hg⟩
    exact ⟨(groups_exact s p c a b ho).mpr ⟨hA,hB,hC⟩,hg⟩

theorem base_symm : ∀ s (a b:W),baseB s a b=baseB s b a := by decide +kernel

theorem reconstruct {G:Graph 11}{s p:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    concrete s p (groupMask G s p false) (groupMask G s p true)=G := by
  apply graph_ext
  intro a b
  have he:(concrete s p (groupMask G s p false) (groupMask G s p true)).adj a b=true ↔G.adj a b=true := by
    unfold concrete
    rw [graph_adj_exact,List.mem_append,List.mem_append]
    constructor
    · rintro ⟨_,he|he|he⟩
      · exact h.base a b he
      · rcases he with he|he <;> exact (edgesFrom_actual.mp he).2.2.2.2
      · rcases he with he|he <;> exact adj_symm (edgesFrom_actual.mp he).2.2.2.2
    · intro he
      have hne:=adj_ne he
      refine ⟨hne,?_⟩
      cases hb:baseB s a b
      · have hc:=h.parity a b he hb
        rcases lt_or_gt_of_ne hne with hab|hab
        · apply Or.inr;apply Or.inl
          cases hca:color s p a
          · exact Or.inl (edgesFrom_actual.mpr ⟨hab,hca,hc ▸ hca,hb,he⟩)
          · exact Or.inr (edgesFrom_actual.mpr ⟨hab,hca,hc ▸ hca,hb,he⟩)
        · have hs:=base_symm s b a
          apply Or.inr;apply Or.inr
          cases hca:color s p a
          · exact Or.inl (edgesFrom_actual.mpr ⟨hab,hc ▸ hca,hca,hs.trans hb,adj_symm he⟩)
          · exact Or.inr (edgesFrom_actual.mpr ⟨hab,hc ▸ hca,hca,hs.trans hb,adj_symm he⟩)
      · exact Or.inl rfl
  cases h1:(concrete s p (groupMask G s p false) (groupMask G s p true)).adj a b <;> cases h2:G.adj a b <;> simp_all

theorem group_degree_exact {G:Graph 11}{s p c:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M)
    {v:W}(hv:color s p v=c) : degree (groupGraph s p c (groupMask G s p c)) v=degree G v := by
  have he (w:W):(groupGraph s p c (groupMask G s p c)).adj v w=G.adj v w := by
    have hh:(groupGraph s p c (groupMask G s p c)).adj v w=true↔G.adj v w=true := by
      unfold groupGraph
      rw [graph_adj_exact]
      constructor
      · rintro ⟨_,he|he|he⟩
        · exact h.base _ _ he
        · exact (edgesFrom_actual.mp he).2.2.2.2
        · exact adj_symm (edgesFrom_actual.mp he).2.2.2.2
      · intro he
        have hn:=adj_ne he
        refine ⟨hn,?_⟩
        cases hb:baseB s v w
        · have hc:=h.parity v w he hb
          rcases lt_or_gt_of_ne hn with ho|ho
          · exact Or.inr (Or.inl (edgesFrom_actual.mpr ⟨ho,hv,hc ▸ hv,hb,he⟩))
          · have hs:=base_symm s w v
            exact Or.inr (Or.inr (edgesFrom_actual.mpr ⟨ho,hc ▸ hv,hv,hs.trans hb,adj_symm he⟩))
        · exact Or.inl rfl
    cases h1:(groupGraph s p c (groupMask G s p c)).adj v w <;> cases h2:G.adj v w <;> simp_all
  unfold degree
  congr 1
  funext w
  exact he w

noncomputable section
open Classical

def lowVertices (G:Graph 11)(s:Bool) : Finset W := Finset.univ.filter (fun v=>v≠root s true∧v≠root s false∧degree G v=2)

theorem low_covered {G:Graph 11}{s p:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    lowVertices G s ⊆ ({r 2,r 3}:Finset W) := by
  intro v hv
  obtain ⟨_,h0,h1,hdeg⟩:=Finset.mem_filter.mp hv
  have he:∃ i,v=r i:=by
    by_contra! hn
    have hhi:=h.degreeHigh v hn
    omega
  obtain ⟨i,hi⟩:=he
  fin_cases i
  · exact False.elim (h0 (hi.trans h.start))
  · exact False.elim (h1 (hi.trans h.finalRoot))
  · exact Finset.mem_insert.mpr (Or.inl hi)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hi))

theorem groupLow_exact {G:Graph 11}{s p c:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    groupLow s p c (groupMask G s p c)=((lowVertices G s).filter (fun v=>color s p v=c)).card := by
  unfold groupLow
  rw [List.countP_eq_length_filter]
  let l := (groupVertices s p c).filter (fun v=>decide (v≠root s true∧v≠root s false∧degree (groupGraph s p c (groupMask G s p c)) v=2))
  have hn:l.Nodup:=by
    unfold l groupVertices
    exact (List.nodup_finRange _).filter _ |>.filter _
  change l.length=_
  rw [←List.toFinset_card_of_nodup hn]
  congr 1
  ext v
  have he : v∈groupVertices s p c↔color s p v=c:=by simp [groupVertices]
  simp only [List.mem_toFinset,l,List.mem_filter,decide_eq_true_eq,he,lowVertices,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hc,h0,h1,hd⟩
    exact ⟨⟨h0,h1,(group_degree_exact h hc).symm.trans hd⟩,hc⟩
  · rintro ⟨⟨h0,h1,hd⟩,hc⟩
    exact ⟨hc,h0,h1,(group_degree_exact h hc).trans hd⟩

theorem total_low {G:Graph 11}{s p:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    groupLow s p false (groupMask G s p false)+groupLow s p true (groupMask G s p true)≤2 := by
  rw [groupLow_exact h,groupLow_exact h]
  let A:=(lowVertices G s).filter (fun v=>color s p v=false)
  let B:=(lowVertices G s).filter (fun v=>color s p v=true)
  have hd:Disjoint A B:=by
    rw [Finset.disjoint_left]
    intro v ha hb
    have ha':color s p v=false:=(Finset.mem_filter.mp ha).2
    have hb':color s p v=true:=(Finset.mem_filter.mp hb).2
    simp_all
  have he:A∪B=lowVertices G s:=by
    ext v
    simp [A,B,←and_or_left]
  change A.card+B.card≤2
  rw [←Finset.card_union_of_disjoint hd,he]
  exact (Finset.card_le_card (low_covered h)).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem group_ok_actual {G:Graph 11}{s p c:Bool}{r:Test→W}{M:Test→W→W}(h:Normalized s p G r M) :
    groupOK s p c (groupMask G s p c)=true := by
  simp only [groupOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro v hv
    have hc:color s p v=c:=by simpa [groupVertices] using hv
    rw [group_degree_exact h hc]
    exact h.degreeMin v
  · have ht:=total_low h
    cases c <;> omega

#print axioms reconstruct
#print axioms group_degree_exact
#print axioms total_low
#print axioms group_ok_actual
end
end LovaszMin.ElevenFiniteSemantics
