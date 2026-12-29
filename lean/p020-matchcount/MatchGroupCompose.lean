import MatchCandidateSet
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

theorem group_sum {g n:Nat} (B:Fin g→Finset (Fin n)) (js:List (Fin g))
    (hn:js.Nodup) (hd:∀ i j,i≠j→Disjoint (B i) (B j)) :
    (js.map fun j=>(B j).card).sum=(candidateSet B js.toFinset).card := by
  induction js with
  | nil => simp [candidateSet]
  | cons a js ih =>
    have hN:=List.nodup_cons.mp hn
    have hnot:a∉js.toFinset:=by simpa using hN.1
    have H: candidateSet B (a::js).toFinset=B a∪candidateSet B js.toFinset := by
      ext x
      simp [candidateSet]
    have hd':Disjoint (B a) (candidateSet B js.toFinset) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp hy
      have hne:a≠j:=fun H=>hnot (H.symm ▸ hj)
      exact (Finset.disjoint_left.mp (hd a j hne)) hx hxj
    rw [H,Finset.card_union_of_disjoint hd']
    simp [ih hN.2]

theorem group_sub_cost {g n:Nat} (B:Fin g→Finset (Fin n)) (js:List (Fin g))
    (hb:∀ j,(B j).Nonempty) :
    (js.map fun j=>(B j).card-1).sum+js.length=(js.map fun j=>(B j).card).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have hp:0<(B j).card:=Finset.card_pos.mpr (hb j)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem groups_total_cost {g n:Nat} (B:Fin g→Finset (Fin n))
    (hb:∀ j,(B j).Nonempty) (hd:∀ i j,i≠j→Disjoint (B i) (B j))
    (hcover:∀ x,∃ j,x∈B j) :
    ((List.finRange g).map fun j=>(B j).card-1).sum = n-g := by
  have hU:candidateSet B (List.finRange g).toFinset=Finset.univ:=by
    ext x
    simp only [candidateSet,Finset.mem_biUnion,Finset.mem_univ,iff_true]
    obtain ⟨j,hj⟩:=hcover x
    exact ⟨j,by simp,hj⟩
  have H:=group_sum B (List.finRange g) (List.nodup_finRange g) hd
  rw [hU,Finset.card_univ,Fintype.card_fin] at H
  have HH:=group_sub_cost B (List.finRange g) hb
  rw [H,List.length_finRange] at HH
  omega

def winners {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n)) : Fin g→Fin n :=
  collectData p z B (List.finRange g) (fun _=>z)

theorem winners_min {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n))
    (hb:∀ j,(B j).Nonempty) : ∀ j,winners p z B j∈B j ∧
      ∀ x∈B j,p (winners p z B j)≤p x := by
  intro j
  unfold winners
  rw [collectData_mem p z B (List.finRange g) (fun _=>z) j (by simp)]
  exact groupMin_spec p z (B j) (hb j)

theorem winners_inj {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n))
    (hb:∀ j,(B j).Nonempty) (hd:∀ i j,i≠j→Disjoint (B i) (B j)) :
    Function.Injective (winners p z B) := by
  intro i j h
  by_contra hn
  have hi:=(winners_min p z B hb i).1
  have hj:=(winners_min p z B hb j).1
  rw [h] at hi
  exact (Finset.disjoint_left.mp (hd i j hn)) hi hj

def SelectBound (s k D:Nat) : Prop :=
  ∃ hr:0<k, ∃ hm:k≤s, ∃ t:SmallTree s,
    RepCorrect hr hm t ∧ ∀ q:Fin s→Fin s,Function.Injective q → repCost q t≤D

noncomputable def candidateFinish {n k b D:Nat} (z:Fin n) (S:Finset (Fin n))
    (hsel:∀ s,k≤s→s≤k*b→SelectBound s k D) : SmallTree n :=
  if h:k≤S.card ∧ S.card≤k*b then
    liftSmall (subsetEmb S) (Classical.choose (Classical.choose_spec
      (Classical.choose_spec (hsel S.card h.1 h.2))))
  else .leaf z

theorem candidateFinish_spec {n k b D:Nat} (hr:0<k) (hm:k≤n)
    (z:Fin n) (S:Finset (Fin n)) (hsel:∀ s,k≤s→s≤k*b→SelectBound s k D)
    (p:Fin n→Fin n) (hp:Function.Injective p)
    (hcontain:∀ x,(p x).val<k→x∈S) (hcard:S.card≤k*b) :
    p (repEval p (candidateFinish z S hsel))=repTarget hr hm ∧
      repCost p (candidateFinish z S hsel)≤D := by
  have hk:=contained_card hr hm p hp S hcontain
  have H:=hsel S.card hk hcard
  let t:=Classical.choose (Classical.choose_spec (Classical.choose_spec H))
  have ht:=Classical.choose_spec (Classical.choose_spec (Classical.choose_spec H))
  have He:k≤S.card ∧ S.card≤k*b:=⟨hk,hcard⟩
  unfold candidateFinish
  rw [dif_pos He]
  change p (repEval p (liftSmall (subsetEmb S) t))=repTarget hr hm ∧
    repCost p (liftSmall (subsetEmb S) t)≤D
  refine ⟨contained_rank hr hm p hp S hcontain hk t ht.1,?_⟩
  rw [liftSmall_cost]
  exact ht.2 _ (restricted_inj p (subsetEmb S) hp)

noncomputable def finishGroups {g n k b D:Nat} (z:Fin n) (B:Fin g→Finset (Fin n))
    (t:SmallTree g) (hsel:∀ s,k≤s→s≤k*b→SelectBound s k D)
    (f:Fin g→Fin n) : SmallTree n :=
  if h:Function.Injective f then
    partLift (⟨f,h⟩:Fin g↪Fin n) (fun v=>candidateFinish z (candidateSet B v.2) hsel) (annotate [] t)
  else .leaf z

-- Exact finite composition, depending only on certified selectors for group
-- minima and bounded candidate sets; no hypothetical oracle in the tree.
theorem group_screening_upper {g n k b C D:Nat} (hr:0<k) (hg:k≤g) (hn:k≤n)
    (z:Fin n) (B:Fin g→Finset (Fin n))
    (hb:∀ j,(B j).Nonempty) (hsize:∀ j,(B j).card≤b)
    (hd:∀ i j,i≠j→Disjoint (B i) (B j)) (hcover:∀ x,∃ j,x∈B j)
    (t:SmallTree g) (ht:RepCorrect hr hg t)
    (hcost:∀ q:Fin g→Fin g,Function.Injective q → repCost q t≤C)
    (hsel:∀ s,k≤s→s≤k*b→SelectBound s k D) : SelectBound n k (n-g+C+D) := by
  classical
  let K:=finishGroups z B t hsel
  let T:=collectTree z B K (List.finRange g) (fun _=>z)
  refine ⟨hr,hn,T,?_⟩
  have spec : ∀ p:Fin n→Fin n,Function.Injective p →
      p (repEval p (K (winners p z B)))=repTarget hr hn ∧
      repCost p (K (winners p z B))≤C+D := by
    intro p hp
    let f:=winners p z B
    have hfi:=winners_inj p z B hb hd
    let e:Fin g↪Fin n:=⟨f,hfi⟩
    let v:=partEval (widenRank (restricted p e)) (annotate [] t)
    have hs:=selected_groups hr hg t ht C hcost p e hp
    change v.2.card=k ∧ v.1∈v.2 ∧ (∀ j∈v.2,p (e j)≤p (e v.1)) ∧
      (∀ j∉v.2,p (e v.1)<p (e j)) ∧ partCost (widenRank (restricted p e)) (annotate [] t)≤C at hs
    let S:=candidateSet B v.2
    have hSc:S.card≤k*b:=by
      have H:=candidate_card B v.2 hsize
      rw [hs.1] at H
      exact H
    have hSt:∀ x,(p x).val<k→x∈S:=
      all_top_contained p hp B e v.1 v.2 hs.1 hs.2.2.1 hs.2.2.2.1 hcover
        (fun j x hx=>(winners_min p z B hb j).2 x hx)
    have HF:=candidateFinish_spec hr hn z S hsel p hp hSt hSc
    change p (repEval p (finishGroups z B t hsel f))=repTarget hr hn ∧
      repCost p (finishGroups z B t hsel f)≤C+D
    unfold finishGroups
    rw [dif_pos hfi,partLift_eval,partLift_cost]
    change p (repEval p (candidateFinish z S hsel))=repTarget hr hn ∧
      partCost (widenRank (restricted p e)) (annotate [] t)+repCost p (candidateFinish z S hsel)≤C+D
    exact ⟨HF.1,Nat.add_le_add hs.2.2.2.2 HF.2⟩
  constructor
  · intro p hp
    change p (repEval p (collectTree z B K (List.finRange g) (fun _=>z)))=repTarget hr hn
    rw [collect_eval]
    exact (spec p hp).1
  · intro p hp
    change repCost p (collectTree z B K (List.finRange g) (fun _=>z))≤n-g+C+D
    rw [collect_cost,groups_total_cost B hb hd hcover]
    have H:repCost p (K (winners p z B))≤C+D:=(spec p hp).2
    change n-g+repCost p (K (winners p z B))≤n-g+C+D
    omega

#print axioms groups_total_cost
#print axioms candidateFinish_spec
#print axioms group_screening_upper
end MatchingCount.SelectionLift

