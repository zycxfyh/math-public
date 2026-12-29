import MatchMedianFive
import MatchLinearPartition
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

def gatherData {g n:Nat} (p:Fin n→Fin n) (G:Fin g→SmallTree n) :
    List (Fin g)→(Fin g→Fin n)→(Fin g→Fin n)
  | [],a => a
  | j::js,a => gatherData p G js (Function.update a j (repEval p (G j)))

def gatherTree {g n:Nat} (G:Fin g→SmallTree n) (K:(Fin g→Fin n)→SmallTree n) :
    List (Fin g)→(Fin g→Fin n)→SmallTree n
  | [],a => K a
  | j::js,a => bindSmall (fun v=>gatherTree G K js (Function.update a j v)) (G j)

theorem gather_eval {g n:Nat} (p:Fin n→Fin n) (G:Fin g→SmallTree n)
    (K:(Fin g→Fin n)→SmallTree n) (js:List (Fin g)) (a:Fin g→Fin n) :
    repEval p (gatherTree G K js a)=repEval p (K (gatherData p G js a)) := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => simp [gatherTree,gatherData,bindSmall_eval,ih]

theorem gather_cost {g n:Nat} (p:Fin n→Fin n) (G:Fin g→SmallTree n)
    (K:(Fin g→Fin n)→SmallTree n) (js:List (Fin g)) (a:Fin g→Fin n) :
    repCost p (gatherTree G K js a)=(js.map fun j=>repCost p (G j)).sum+
      repCost p (K (gatherData p G js a)) := by
  induction js generalizing a with
  | nil => simp [gatherTree,gatherData]
  | cons j js ih => simp [gatherTree,gatherData,bindSmall_cost,ih];omega

theorem gather_untouched {g n:Nat} (p:Fin n→Fin n) (G:Fin g→SmallTree n)
    (js:List (Fin g)) (a:Fin g→Fin n) (i:Fin g) (hi:i∉js) :
    gatherData p G js a i=a i := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    have hn:i≠j:=fun h=>hi (List.mem_cons.mpr (Or.inl h))
    have hjs:i∉js:=fun h=>hi (List.mem_cons_of_mem _ h)
    simp [gatherData,ih _ hjs,Function.update_of_ne hn]

theorem gather_chosen {g n:Nat} (p:Fin n→Fin n) (G:Fin g→SmallTree n)
    (js:List (Fin g)) (a:Fin g→Fin n) (i:Fin g) (hi:i∈js) :
    gatherData p G js a i=repEval p (G i) := by
  induction js generalizing a with
  | nil => contradiction
  | cons j js ih =>
    by_cases h:i∈js
    · exact ih _ h
    · have hij:i=j:=(List.mem_cons.mp hi).resolve_right h
      subst i
      simp [gatherData,gather_untouched p G js _ j h]

theorem sum_cost_le {g n D:Nat} (p:Fin n→Fin n) (G:Fin g→SmallTree n)
    (js:List (Fin g)) (h:∀j,repCost p (G j)≤D) :
    (js.map fun j=>repCost p (G j)).sum≤D*js.length := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have hh:=h j
    omega

theorem union_uniform_card {g n c:Nat} (B:Fin g→Finset (Fin n)) (S:Finset (Fin g))
    (hc:∀i,(B i).card=c) (hd:∀ i j,i≠j→Disjoint (B i) (B j)) :
    (candidateSet B S).card=c*S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [candidateSet]
  | insert a S ha ih =>
    have H:candidateSet B (insert a S)=B a∪candidateSet B S:=by
      ext x
      simp [candidateSet]
    have hh:Disjoint (B a) (candidateSet B S):=by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp hy
      have hne:a≠j:=fun He=>ha (He.symm ▸ hj)
      exact (Finset.disjoint_left.mp (hd a j hne)) hx hxj
    rw [H,Finset.card_union_of_disjoint hh,ih,hc,Finset.card_insert_of_notMem ha,Nat.mul_succ]
    omega

theorem pivot_bounds {g n:Nat} (h:5*g≤n) (hg:0<g)
    (p:Fin n→Fin n) (hp:Function.Injective p)
    (t:SmallTree g) (ht:RepCorrect (by omega :0<(g+1)/2) (by omega:(g+1)/2≤g) t)
    (f:Fin g→Fin n) (hf:∀ j,f j=repEval p (fiveMedian h j)) :
    ∃ hfi:Function.Injective f,
      let e : Fin g↪Fin n:=⟨f,hfi⟩
      let w:=repEval (restricted p e) t
      3*((g+1)/2)≤(p (f w)).val+1 ∧
      3*(g-(g+1)/2+1)≤n-(p (f w)).val := by
  classical
  have ev:∀ j, f j∈fiveSet h j ∧
    (∃ L : Finset (Fin n), L⊆fiveSet h j ∧ L.card=3 ∧ ∀ x∈L,p x≤p (f j)) ∧
    (∃ U : Finset (Fin n), U⊆fiveSet h j ∧ U.card=3 ∧ ∀ x∈U,p (f j)≤p x) := by
    intro j
    rw [hf j]
    exact fiveMedian_evidence h j p hp
  have hfi:Function.Injective f:=by
    intro i j he
    by_contra hn
    have hh:=(ev i).1
    rw [he] at hh
    exact (Finset.disjoint_left.mp (fiveDisjoint h i j hn)) hh (ev j).1
  refine ⟨hfi,?_⟩
  let e:Fin g↪Fin n:=⟨f,hfi⟩
  let q:=restricted p e
  let w:=repEval q t
  have hqi:=restricted_inj p e hp
  have hw:(q w).val=(g+1)/2-1:=congrArg Fin.val (ht q hqi)
  let A:=beforeSet (fun j=>(q j).val) w
  have hA:A.card=(g+1)/2-1:=by rw [before_card q hqi w,hw]
  have hn:w∉A:=by simp [A,beforeSet]
  let S:=insert w A
  let T:=(Finset.univ : Finset (Fin g))\A
  have hs:S.card=(g+1)/2:=by
    rw [Finset.card_insert_of_notMem hn,hA];omega
  have htt:T.card=g-(g+1)/2+1:=by
    change ((Finset.univ : Finset (Fin g))\A).card=_
    rw [Finset.card_sdiff]
    simp [hA]
    omega
  let L:=fun j=>Classical.choose (ev j).2.1
  let U:=fun j=>Classical.choose (ev j).2.2
  have hL:∀j,L j⊆fiveSet h j ∧ (L j).card=3 ∧ ∀ x∈L j,p x≤p (f j) :=
    fun j=>Classical.choose_spec (ev j).2.1
  have hU:∀j,U j⊆fiveSet h j ∧ (U j).card=3 ∧ ∀ x∈U j,p (f j)≤p x :=
    fun j=>Classical.choose_spec (ev j).2.2
  have hLd:∀i j,i≠j→Disjoint (L i) (L j):=by
    intro i j hne
    exact Disjoint.mono (hL i).1 (hL j).1 (fiveDisjoint h i j hne)
  have hUd:∀i j,i≠j→Disjoint (U i) (U j):=by
    intro i j hne
    exact Disjoint.mono (hU i).1 (hU j).1 (fiveDisjoint h i j hne)
  have hLc:=union_uniform_card L S (fun j=>(hL j).2.1) hLd
  have hUc:=union_uniform_card U T (fun j=>(hU j).2.1) hUd
  have hls:candidateSet L S⊆insert (f w) (lowSet p (f w)):=by
    intro x hx
    obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp hx
    have H:p (f j)≤p (f w):=by
      rcases Finset.mem_insert.mp hj with he|he
      · subst j;exact le_rfl
      · have Hq:q j<q w:=(Finset.mem_filter.mp he).2
        exact le_of_lt ((restricted_lt p e j w).mp Hq)
    have HH: p x≤p (f w):=((hL j).2.2 x hxj).trans H
    by_cases he:x=f w
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne HH (fun he'=>he (hp he'))⟩))
  have hUs:candidateSet U T⊆(Finset.univ \ lowSet p (f w)):=by
    intro x hx
    obtain ⟨j,hj,hxj⟩:=Finset.mem_biUnion.mp hx
    have H:p (f w)≤p (f j):=by
      by_contra hbad
      have Hq:q j<q w:=(restricted_lt p e j w).mpr (lt_of_not_ge hbad)
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Hq⟩)
    have HH:p (f w)≤p x:=H.trans ((hU j).2.2 x hxj)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hbad=>
      (not_lt_of_ge HH) (Finset.mem_filter.mp hbad).2⟩
  have hlow:=Finset.card_le_card hls
  have hhigh:=Finset.card_le_card hUs
  have hnot:f w∉lowSet p (f w):=by simp [lowSet]
  rw [hLc,hs,Finset.card_insert_of_notMem hnot,low_card p hp] at hlow
  rw [hUc,htt,Finset.card_sdiff] at hhigh
  simp only [Finset.inter_univ,Finset.card_univ,Fintype.card_fin,low_card p hp] at hhigh
  exact ⟨hlow,hhigh⟩

#print axioms gather_eval
#print axioms gather_cost
#print axioms pivot_bounds
end MatchingCount.SelectionLift

