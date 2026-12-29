import MatchLinearFinish
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero FullPair

noncomputable def afterMedians {g n k:Nat} (z:Fin n) (rec:RecBound n) (t:SmallTree g)
    (f:Fin g→Fin n) : SmallTree n :=
  if hf:Function.Injective f then
    bindSmall (finishPivot z rec k) (liftSmall (⟨f,hf⟩:Fin g↪Fin n) t)
  else .leaf z

theorem median_step {n k:Nat} (hn:120<n) (hr:0<k) (hm:k≤n) (rec:RecBound n) :
    SelectBound n k (100*n) := by
  classical
  let g:=n/5
  have hg:0<g:=by dsimp [g];omega
  have hgn:g<n:=by dsimp [g];omega
  have hcap:5*g≤n:=by dsimp [g];omega
  have hgr:0<(g+1)/2:=by omega
  have hgm:(g+1)/2≤g:=by omega
  obtain ⟨_,_,t,ht,htcost⟩:=rec g hgn ((g+1)/2) hgr hgm
  let z:Fin n:=⟨0,by omega⟩
  let G:=fiveMedian hcap
  let K:=afterMedians (k:=k) z rec t
  let T:=gatherTree G K (List.finRange g) (fun _=>z)
  refine ⟨hr,hm,T,?_⟩
  have spec:∀ p:Fin n→Fin n,Function.Injective p →
      let f:=gatherData p G (List.finRange g) (fun _=>z)
      p (repEval p (K f))=repTarget hr hm ∧
        repCost p (K f)+10*g≤100*n := by
    intro p hp
    let f:=gatherData p G (List.finRange g) (fun _=>z)
    have hf:∀ j,f j=repEval p (fiveMedian hcap j):=fun j=>
      gather_chosen p G (List.finRange g) (fun _=>z) j (by simp)
    obtain ⟨hfi,H⟩:=pivot_bounds hcap hg p hp t ht f hf
    let e:Fin g↪Fin n:=⟨f,hfi⟩
    let w:=repEval (restricted p e) t
    let v:=f w
    change 3*((g+1)/2)≤(p v).val+1 ∧ 3*(g-(g+1)/2+1)≤n-(p v).val at H
    have hh1 : 3*((n/5+1)/2)≤(p v).val+1:=H.1
    have hh2 : 3*(n/5-(n/5+1)/2+1)≤n-(p v).val:=H.2
    have hb:=balanced_branches (p v).isLt hh1 hh2
    have hbmax:10*max (p v).val (n-1-(p v).val)≤7*n+12:=by
      by_cases hle:(p v).val≤n-1-(p v).val
      · rw [max_eq_right hle];exact hb.2
      · rw [max_eq_left (le_of_not_ge hle)];exact hb.1
    have budget:=induction_budget hn hbmax
    have HF:=finishPivot_spec z rec hr hm p hp v
    change p (repEval p (afterMedians (k:=k) z rec t f))=repTarget hr hm ∧
      repCost p (afterMedians (k:=k) z rec t f)+10*g≤100*n
    unfold afterMedians
    rw [dif_pos hfi,bindSmall_eval,bindSmall_cost,liftSmall_eval,liftSmall_cost]
    change p (repEval p (finishPivot z rec k v))=repTarget hr hm ∧
      repCost (restricted p e) t+repCost p (finishPivot z rec k v)+10*g≤100*n
    refine ⟨HF.1,?_⟩
    have hmid:=htcost (restricted p e) (restricted_inj p e hp)
    change 10*g+100*g+(n-1)+100*max (p v).val (n-1-(p v).val)≤100*n at budget
    omega
  constructor
  · intro p hp
    change p (repEval p (gatherTree G K (List.finRange g) (fun _=>z)))=repTarget hr hm
    rw [gather_eval]
    exact (spec p hp).1
  · intro p hp
    change repCost p (gatherTree G K (List.finRange g) (fun _=>z))≤100*n
    rw [gather_cost]
    have H:=sum_cost_le p G (List.finRange g) (fun j=>fiveMedian_cost hcap j p)
    rw [List.length_finRange] at H
    have HH:repCost p (K (gatherData p G (List.finRange g) (fun _=>z)))+10*g≤100*n:=(spec p hp).2
    omega

theorem linear_select_100 : LinearSelection 100 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hr hm
    by_cases hn:n≤120
    · exact selectBound_mono (small_select hr hm hn) (by omega)
    · exact median_step (by omega) hr hm (fun s hs k hk hks=>ih s hs k hk hks)

theorem unconditional_interval_screen {n g k b:Nat} (hr:0<k) (hg:k≤g) (hn:k≤n)
    (hb:0<b) (hgap:(g-1)*b<n) (hcap:n≤g*b) :
    SelectBound n k (n-g+100*g+100*(k*b)) :=
  linear_screening hr hg hn hb hgap hcap linear_select_100

#print axioms median_step
#print axioms linear_select_100
#print axioms unconditional_interval_screen
end MatchingCount.SelectionLift

