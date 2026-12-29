import MatchLinearRecurrence
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def RecBound (n:Nat) : Prop :=
  ∀ s, s<n → ∀ k,0<k → k≤s → SelectBound s k (100*s)

noncomputable def recurseSubset {n:Nat} (z:Fin n) (rec:RecBound n) (S:Finset (Fin n)) (k:Nat) : SmallTree n :=
  if h:S.card<n ∧ 0<k ∧ k≤S.card then
    liftSmall (subsetEmb S) (Classical.choose (Classical.choose_spec
      (Classical.choose_spec (rec S.card h.1 k h.2.1 h.2.2))))
  else .leaf z

theorem recurseSubset_spec {n k:Nat} (z:Fin n) (rec:RecBound n)
    (S:Finset (Fin n)) (hs:S.card<n) (hr:0<k) (hm:k≤n) (hk:k≤S.card)
    (p:Fin n→Fin n) (hp:Function.Injective p) (hcontain:∀ x,(p x).val<k→x∈S) :
    p (repEval p (recurseSubset z rec S k))=repTarget hr hm ∧
      repCost p (recurseSubset z rec S k)≤100*S.card := by
  have H:=rec S.card hs k hr hk
  let t:=Classical.choose (Classical.choose_spec (Classical.choose_spec H))
  have ht:=Classical.choose_spec (Classical.choose_spec (Classical.choose_spec H))
  have he:S.card<n ∧ 0<k ∧ k≤S.card:=⟨hs,hr,hk⟩
  unfold recurseSubset
  rw [dif_pos he]
  change p (repEval p (liftSmall (subsetEmb S) t))=repTarget hr hm ∧
    repCost p (liftSmall (subsetEmb S) t)≤100*S.card
  refine ⟨contained_rank hr hm p hp S hcontain hk t ht.1,?_⟩
  rw [liftSmall_cost]
  exact ht.2 _ (restricted_inj p (subsetEmb S) hp)

noncomputable def finishSide {n:Nat} (z:Fin n) (rec:RecBound n) (k:Nat) (w:Fin n)
    (v:Finset (Fin n)×Finset (Fin n)) : SmallTree n :=
  if k≤v.1.card then recurseSubset z rec v.1 k
  else if k=v.1.card+1 then .leaf w
  else reverseSmall (recurseSubset z rec v.2 (n-k+1))

noncomputable def finishPivot {n:Nat} (z:Fin n) (rec:RecBound n) (k:Nat) (w:Fin n) : SmallTree n :=
  partitionTree w (restList w) (finishSide z rec k w)

theorem finishPivot_spec {n k:Nat} (z:Fin n) (rec:RecBound n)
    (hr:0<k) (hm:k≤n) (p:Fin n→Fin n) (hp:Function.Injective p) (w:Fin n) :
    p (repEval p (finishPivot z rec k w))=repTarget hr hm ∧
      repCost p (finishPivot z rec k w)≤(n-1)+100*max ((p w).val) (n-1-(p w).val) := by
  classical
  let L:=lowSet p w
  let U:=highSet p w
  have hL:L.card=(p w).val:=low_card p hp w
  have hU:U.card=n-1-(p w).val:=high_card p hp w
  have hw:=(p w).isLt
  have hLs:L.card<n:=by omega
  have hUs:U.card<n:=by omega
  unfold finishPivot
  rw [partition_eval,partition_cost,partition_rest p hp,restList_length]
  change p (repEval p (finishSide z rec k w (L,U)))=repTarget hr hm ∧
    n-1+repCost p (finishSide z rec k w (L,U))≤_
  by_cases hlow:k≤L.card
  · have hcontain:=lower_contained p w (show k≤(p w).val by omega)
    have H:=recurseSubset_spec z rec L hLs hr hm hlow p hp hcontain
    simp only [finishSide,hlow,ite_true]
    refine ⟨H.1,?_⟩
    have hh:=Nat.mul_le_mul_left 100 (le_max_left (p w).val (n-1-(p w).val))
    rw [hL] at H
    omega
  · by_cases he:k=L.card+1
    · have hlow' : ¬ L.card+1≤L.card := by omega
      simp only [finishSide,he,hlow',ite_false,ite_true,repEval,repCost]
      constructor
      · apply Fin.ext
        change (p w).val=(L.card+1)-1
        omega
      · omega
    · have hhigh:(p w).val+1<k:=by omega
      have hr':0<n-k+1:=by omega
      have hm':n-k+1≤n:=by omega
      have hk':n-k+1≤U.card:=by omega
      let p':Fin n→Fin n:=reverseRank∘p
      have hp':Function.Injective p':=reverseRank_inj.comp hp
      have H:=recurseSubset_spec z rec U hUs hr' hm' hk' p' hp'
        (upper_contained p w hm hhigh)
      simp only [finishSide,hlow,ite_false,he,reverseSmall_eval,reverseSmall_cost]
      change p (repEval p' (recurseSubset z rec U (n-k+1)))=repTarget hr hm ∧
        n-1+repCost p' (recurseSubset z rec U (n-k+1))≤_
      constructor
      · have HH:=congrArg Fin.val H.1
        change n-1-(p (repEval p' (recurseSubset z rec U (n-k+1)))).val=(n-k+1)-1 at HH
        have hv:=(p (repEval p' (recurseSubset z rec U (n-k+1)))).isLt
        apply Fin.ext
        change (p (repEval p' (recurseSubset z rec U (n-k+1)))).val=k-1
        omega
      · have hh:=Nat.mul_le_mul_left 100 (le_max_right (p w).val (n-1-(p w).val))
        rw [hU] at H
        omega

#print axioms recurseSubset_spec
#print axioms finishPivot_spec
end MatchingCount.SelectionLift

