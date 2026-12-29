import MatchLinearBase
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def fiveEmb {g n:Nat} (h:5*g≤n) (j:Fin g) : Fin 5↪Fin n :=
  ⟨fun a=>⟨5*j.val+a.val,by have hj:=j.isLt;have ha:=a.isLt;omega⟩,
    fun a b he=>Fin.ext (by
      have H:=congrArg (fun x:Fin n=>x.val) he
      change 5*j.val+a.val=5*j.val+b.val at H
      omega)⟩

def fiveSet {g n:Nat} (h:5*g≤n) (j:Fin g) : Finset (Fin n) :=
  Finset.univ.map (fiveEmb h j)

theorem fiveDisjoint {g n:Nat} (h:5*g≤n) (i j:Fin g) (hne:i≠j) :
    Disjoint (fiveSet h i) (fiveSet h j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,ha⟩:=Finset.mem_map.mp hx
  obtain ⟨b,_,hb⟩:=Finset.mem_map.mp hy
  have H:=congrArg (fun x:Fin n=>x.val) (ha.trans hb.symm)
  change 5*i.val+a.val=5*j.val+b.val at H
  have hi:=a.isLt
  have hj:=b.isLt
  exact hne (Fin.ext (by omega))

def fiveMedian {g n:Nat} (h:5*g≤n) (j:Fin g) : SmallTree n :=
  liftSmall (fiveEmb h j) (sortingSelect (k:=3) (0:Fin 5))

theorem fiveMedian_cost {g n:Nat} (h:5*g≤n) (j:Fin g) (p:Fin n→Fin n) :
    repCost p (fiveMedian h j)≤10 := by
  unfold fiveMedian
  rw [liftSmall_cost]
  exact sortingSelect_cost _ _

theorem fiveMedian_evidence {g n:Nat} (h:5*g≤n) (j:Fin g) (p:Fin n→Fin n)
    (hp:Function.Injective p) :
    let v:=repEval p (fiveMedian h j)
    v∈fiveSet h j ∧
    (∃ L : Finset (Fin n), L⊆fiveSet h j ∧ L.card=3 ∧ ∀ x∈L,p x≤p v) ∧
    (∃ U : Finset (Fin n), U⊆fiveSet h j ∧ U.card=3 ∧ ∀ x∈U,p v≤p x) := by
  let e:=fiveEmb h j
  let q:=restricted p e
  let t:=sortingSelect (k:=3) (0:Fin 5)
  let a:=repEval q t
  have hqi:=restricted_inj p e hp
  have H:=sortingSelect_correct (by decide :0<3) (by decide:3≤5) (0:Fin 5) q hqi
  change q a=repTarget (by decide:0<3) (by decide:3≤5) at H
  let L:=beforeSet (fun x=>(p (e x)).val) a
  have hl:L.card=2:=congrArg Fin.val H
  have hnot:a∉L:=by simp [L,beforeSet]
  have hv:repEval p (fiveMedian h j)=e a:=liftSmall_eval p e t
  change repEval p (fiveMedian h j)∈fiveSet h j ∧ _
  rw [hv]
  refine ⟨Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_ ,?_⟩
  · refine ⟨(insert a L).map e,?_ ,?_ ,?_⟩
    · intro x hx
      obtain ⟨b,_,he⟩:=Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,he⟩
    · rw [Finset.card_map,Finset.card_insert_of_notMem hnot,hl]
    · intro x hx
      obtain ⟨b,hb,he⟩:=Finset.mem_map.mp hx
      change e b=x at he
      subst x
      rcases Finset.mem_insert.mp hb with hba|hb
      · subst b;exact le_rfl
      · exact le_of_lt (Finset.mem_filter.mp hb).2
  · refine ⟨(Finset.univ \ L).map e,?_ ,?_ ,?_⟩
    · intro x hx
      obtain ⟨b,_,he⟩:=Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨b,Finset.mem_univ _,he⟩
    · rw [Finset.card_map,Finset.card_sdiff]
      simp [hl]
    · intro x hx
      obtain ⟨b,hb,he⟩:=Finset.mem_map.mp hx
      change e b=x at he
      subst x
      have hne: b∉L:=(Finset.mem_sdiff.mp hb).2
      exact le_of_not_gt (fun hh=>hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))

#print axioms fiveDisjoint
#print axioms fiveMedian_cost
#print axioms fiveMedian_evidence
end MatchingCount.SelectionLift

