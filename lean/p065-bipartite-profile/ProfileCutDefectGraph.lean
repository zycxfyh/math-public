import ProfileRealPowerNative

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

/-- Original unordered graph edges whose endpoints both lie in a part. -/
def cutPartFinset (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) :
    Finset (Sym2 (A ⊕ B)) := by
  classical
  exact G.edgeFinset.filter (fun e=>e.toFinset⊆Finset.univ.filter (fun v=>q v=i))

lemma cutEdge_card_native {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard=G.edgeFinset.card := by
  classical
  exact Set.ncard_eq_toFinset_card' _

lemma cutPart_card_native (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) :
    partEdges G q i=(cutPartFinset G q i).card := by
  classical
  let s : Finset (A ⊕ B):=Finset.univ.filter (fun v=>q v=i)
  have hS : (↑s : Set (A ⊕ B))={v | q v=i} := by ext v; simp [s]
  have h := SimpleGraph.card_filter_edgeFinset_toFinset_subset (G:=G) s
  simp only [SimpleGraph.edgeFinset,←Set.ncard_eq_toFinset_card'] at h
  rw [hS] at h
  exact h.symm

lemma cutPart_sdiff (G H : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) :
    cutPartFinset (G\H) q i=cutPartFinset G q i\cutPartFinset H q i := by
  classical
  ext e
  simp only [cutPartFinset,Finset.mem_filter,Finset.mem_sdiff,SimpleGraph.mem_edgeFinset,
    SimpleGraph.edgeSet_sdiff,Set.mem_sdiff]
  tauto

lemma cutPart_edge_balance (G K : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) :
    partEdges G q i+partEdges (K\G) q i=
      partEdges K q i+partEdges (G\K) q i := by
  classical
  simp only [cutPart_card_native,cutPart_sdiff]
  have h:=Finset.card_sdiff_add_card_inter (cutPartFinset G q i) (cutPartFinset K q i)
  have h':=Finset.card_sdiff_add_card_inter (cutPartFinset K q i) (cutPartFinset G q i)
  rw [Finset.inter_comm (cutPartFinset K q i)] at h'
  omega

lemma cutPart_sum_le_edges (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) :
    (∑ i,partEdges G q i)≤G.edgeSet.ncard := by
  classical
  have hd : (↑(Finset.univ : Finset C) : Set C).PairwiseDisjoint (cutPartFinset G q) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have hi':= (Finset.mem_filter.mp (show e∈G.edgeFinset.filter
      (fun e=>e.toFinset⊆Finset.univ.filter (fun v=>q v=i)) from hi)).2
    have hj':= (Finset.mem_filter.mp (show e∈G.edgeFinset.filter
      (fun e=>e.toFinset⊆Finset.univ.filter (fun v=>q v=j)) from hj)).2
    obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
    exact hij ((Finset.mem_filter.mp (hi' hv)).2.symm.trans
      (Finset.mem_filter.mp (hj' hv)).2)
  simp only [cutPart_card_native,cutEdge_card_native]
  rw [←Finset.card_biUnion hd]
  apply Finset.card_le_card
  intro e he
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp he
  exact (Finset.mem_filter.mp (show e∈G.edgeFinset.filter
    (fun e=>e.toFinset⊆Finset.univ.filter (fun v=>q v=i)) from hi)).1

lemma cutPart_choose_bound (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C)
    {m : ℕ} (hq : balanced m q) (i : C) : partEdges G q i≤m.choose 2 := by
  classical
  unfold partEdges
  rw [cutEdge_card_native,←hq i]
  exact SimpleGraph.card_edgeFinset_le_card_choose_two

def cutMissingPairs (G : SimpleGraph (A ⊕ B)) : Finset (A×B) := by
  classical
  exact Finset.univ.filter (fun uv=>¬G.Adj (.inl uv.1) (.inr uv.2))

def cutMissingPart (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) : ℕ :=
  ((cutMissingPairs G).filter (fun uv=>q (.inl uv.1)=i ∧ q (.inr uv.2)=i)).card

lemma cutMissing_card_bound (G : SimpleGraph (A ⊕ B)) :
    (cutMissingPairs G).card≤Fintype.card A*Fintype.card B := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (A×B)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by simp

/-- Missing cross pairs are literally the original missing unordered edges
in the induced part. Restrict the old crossEdge bijection. -/
lemma cutMissing_part_native (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) :
    partEdges (completeBipartiteGraph A B\G) q i=cutMissingPart G q i := by
  classical
  let K:=completeBipartiteGraph A B
  let W:={v : Fiber (leftMap q) i × Fiber (rightMap q) i //
      ¬G.Adj (.inl v.1.val) (.inr v.2.val)}
  let f : W→Sym2 (Fiber q i):=fun v=>crossEdge q i v.val
  have hf : Function.Injective f := fun u v huv=>Subtype.ext
    (crossEdge_injective q i huv)
  have hr : ((K\G).induce {v | q v=i}).edgeSet=Set.range f := by
    ext e
    constructor
    · intro he
      have hsub : (K\G).induce {v | q v=i}≤K.induce {v | q v=i} :=
        fun _ _ h=>h.1
      have hK : e∈(K.induce {v | q v=i}).edgeSet:=
        SimpleGraph.edgeSet_mono hsub he
      have heq := crossEdge_range q i
      change (K.induce {v | q v=i}).edgeSet=Set.range (crossEdge q i) at heq
      rw [heq] at hK
      obtain ⟨v,hv⟩:=hK
      rw [←hv] at he
      have hn : ¬G.Adj (.inl v.1.val) (.inr v.2.val):=he.2
      exact ⟨⟨v,hn⟩,hv⟩
    · rintro ⟨v,rfl⟩
      change K.Adj (.inl v.val.1.val) (.inr v.val.2.val) ∧
        ¬G.Adj (.inl v.val.1.val) (.inr v.val.2.val)
      exact ⟨by simp [K,completeBipartiteGraph],v.property⟩
  let T := (cutMissingPairs G).filter
    (fun uv=>q (.inl uv.1)=i ∧ q (.inr uv.2)=i)
  have hmem (v : A×B) : v∈T ↔
      ¬G.Adj (.inl v.1) (.inr v.2) ∧ q (.inl v.1)=i ∧ q (.inr v.2)=i := by
    simp [T,cutMissingPairs]
  let e : W≃T :=
    { toFun := fun v=>⟨(v.val.1.val,v.val.2.val),
        (hmem _).mpr ⟨v.property,v.val.1.property,v.val.2.property⟩⟩
      invFun := fun v=>⟨(⟨v.val.1,((hmem _).mp v.property).2.1⟩,
        ⟨v.val.2,((hmem _).mp v.property).2.2⟩),((hmem _).mp v.property).1⟩
      left_inv := by rintro ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,hn⟩; rfl
      right_inv := by rintro ⟨⟨a,b⟩,hv⟩; rfl }
  change ((K\G).induce {v | q v=i}).edgeSet.ncard=T.card
  rw [hr,Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card]
  simpa using Fintype.card_congr e

lemma cutMissing_part_le (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) (i : C) :
    cutMissingPart G q i≤leftCount q i*rightCount q i := by
  rw [←cutMissing_part_native,←complete_part_edges]
  exact part_edges_mono sdiff_le q i

#print axioms cutPart_card_native
#print axioms cutPart_edge_balance
#print axioms cutPart_sum_le_edges
#print axioms cutPart_choose_bound
#print axioms cutMissing_part_native
#print axioms cutMissing_part_le
end
end SparsePartition.RealPower