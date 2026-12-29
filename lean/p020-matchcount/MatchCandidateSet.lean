import MatchGroupMin
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def candidateSet {g n:Nat} (B:Fin g→Finset (Fin n)) (S:Finset (Fin g)) :
    Finset (Fin n) := S.biUnion B

theorem candidate_card {g n b:Nat} (B:Fin g→Finset (Fin n)) (S:Finset (Fin g))
    (hb:∀ j,(B j).card≤b) : (candidateSet B S).card≤S.card*b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [candidateSet]
  | insert a S ha ih =>
    have H : candidateSet B (insert a S)=B a∪candidateSet B S := by
      ext x
      simp [candidateSet,or_and_right,exists_or]
    rw [H,Finset.card_insert_of_notMem ha,Nat.add_mul]
    have hh:=Finset.card_union_le (B a) (candidateSet B S)
    have hb':=(hb a)
    omega

theorem all_top_contained {g n k:Nat} (p:Fin n→Fin n) (hp:Function.Injective p)
    (B:Fin g→Finset (Fin n)) (e:Fin g↪Fin n) (w:Fin g) (S:Finset (Fin g))
    (hS:S.card=k) (hle:∀ j∈S,p (e j)≤p (e w))
    (hgt:∀ j∉S,p (e w)<p (e j))
    (hcover:∀ x,∃ j,x∈B j) (hmin:∀ j x,x∈B j→p (e j)≤p x) :
    ∀ x,(p x).val<k→x∈candidateSet B S := by
  intro x hx
  by_contra hn
  obtain ⟨j,hj⟩:=hcover x
  have hjnot:j∉S:=fun h=>hn (Finset.mem_biUnion.mpr ⟨j,h,hj⟩)
  have H:S.map e ⊆ beforeSet (fun y=>(p y).val) x := by
    intro y hy
    obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hy
    subst y
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hle a ha).trans_lt ((hgt j hjnot).trans_le (hmin j x hj))⟩
  have hh:=Finset.card_le_card H
  rw [Finset.card_map,hS,before_card p hp x] at hh
  omega

noncomputable def subsetEquiv {n:Nat} (S:Finset (Fin n)) : Fin S.card ≃ ↥S :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥S = S.card)).symm

noncomputable def subsetEmb {n:Nat} (S:Finset (Fin n)) : Fin S.card↪Fin n :=
  ⟨fun i=>(subsetEquiv S i).val,fun a b h=>(subsetEquiv S).injective (Subtype.ext h)⟩

theorem subsetEmb_range {n:Nat} (S:Finset (Fin n)) (x:Fin n) :
    x∈S ↔ ∃ i,subsetEmb S i=x := by
  constructor
  · intro hx
    refine ⟨(subsetEquiv S).symm ⟨x,hx⟩,?_⟩
    change ((subsetEquiv S) ((subsetEquiv S).symm ⟨x,hx⟩)).val=x
    rw [Equiv.apply_symm_apply]
  · rintro ⟨i,hi⟩
    rw [←hi]
    exact (subsetEquiv S i).property

theorem contained_card {n k:Nat} (hr:0<k) (hm:k≤n)
    (p:Fin n→Fin n) (hp:Function.Injective p) (S:Finset (Fin n))
    (hc:∀ x,(p x).val<k→x∈S) : k≤S.card := by
  obtain ⟨y,hy⟩:=Finite.surjective_of_injective hp (repTarget hr hm)
  let T:=insert y (beforeSet (fun x=>(p x).val) y)
  have hT:T.card=k:=by
    have hn:y∉beforeSet (fun x=>(p x).val) y:=by simp [beforeSet]
    rw [Finset.card_insert_of_notMem hn,before_card p hp y,hy]
    change k-1+1=k
    omega
  have hs:T⊆S:=by
    intro x hx
    rcases Finset.mem_insert.mp hx with h|h
    · subst x
      apply hc
      rw [hy]
      change k-1<k
      omega
    · apply hc
      have hh := (Finset.mem_filter.mp h).2
      change (p x).val < (p y).val at hh
      rw [hy] at hh
      change (p x).val<k-1 at hh
      omega
  rw [←hT]
  exact Finset.card_le_card hs

theorem contained_rank {n k:Nat} (hr:0<k) (hm:k≤n)
    (p:Fin n→Fin n) (hp:Function.Injective p) (S:Finset (Fin n))
    (hc:∀ x,(p x).val<k→x∈S) (hk:k≤S.card)
    (t:SmallTree S.card) (ht:RepCorrect hr hk t) :
    p (repEval p (liftSmall (subsetEmb S) t))=repTarget hr hm := by
  let e:=subsetEmb S
  let q:=restricted p e
  obtain ⟨y,hy⟩:=Finite.surjective_of_injective hp (repTarget hr hm)
  have hyS:y∈S:=hc y (by rw [hy];change k-1<k;omega)
  obtain ⟨i,hei⟩:=(subsetEmb_range S y).mp hyS
  have hset:(beforeSet (fun a=>(p (e a)).val) i).map e =
      beforeSet (fun a=>(p a).val) y := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,he⟩:=Finset.mem_map.mp hx
      have H: (p (e j)).val<(p (e i)).val:=(Finset.mem_filter.mp hj).2
      change e j=x at he
      rw [he,hei] at H
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
    · intro hx
      have H:(p x).val<(p y).val:=(Finset.mem_filter.mp hx).2
      have hxs:x∈S:=hc x (by rw [hy] at H;change (p x).val<k-1 at H;omega)
      obtain ⟨j,hj⟩:=(subsetEmb_range S x).mp hxs
      refine Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hj⟩
      change (p (e j)).val<(p (e i)).val
      rw [hj,hei]
      exact H
  have hcnt:=congrArg Finset.card hset
  rw [Finset.card_map,before_card p hp y,hy] at hcnt
  have hq:q i=repTarget hr hk:=by
    apply Fin.ext
    exact hcnt
  have heq:repEval q t=i:=(restricted_inj p e hp) ((ht q (restricted_inj p e hp)).trans hq.symm)
  rw [liftSmall_eval,heq,hei,hy]

#print axioms candidate_card
#print axioms all_top_contained
#print axioms contained_card
#print axioms contained_rank
end MatchingCount.SelectionLift

