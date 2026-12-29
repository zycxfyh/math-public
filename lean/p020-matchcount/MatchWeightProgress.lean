import MatchWeightLeaf
namespace MatchingCount.WeightedLower
open DenseLeaf FullPair

theorem leaf_touched {m : Nat} (hm:32≤m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct (medianKey (m:=m) (by omega :3≤m)) (some r) cs (.leaf w))
    (hf:∃ B,feasible (medianKey (m:=m) (by omega :3≤m)) r B cs) :
    m/8≤(touched cs).card := by
  let k:=medianKey (m:=m) (by omega :3≤m)
  obtain ⟨B,p,hp,hs⟩:=hf
  have hw:p w=k:=hc p hp.1 hs
  let T:=beforeSet (fun x=>(p x).val) w
  have hT:T.card=m-1:=by
    rw [before_card p hp.1.1 w,hw]
    rfl
  have HT : T⊆ Finset.univ \ freeKeys (touched cs) := by
    intro x hx
    have hlt:p x<p w:=(Finset.mem_filter.mp hx).2
    rw [hw] at hlt
    obtain ⟨y,hxy,hy⟩:=leaf_upward k r cs w hc p hp.1 hs x hlt
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hx'
    have hfr:pairOf x∉touched cs:=(Finset.mem_filter.mp hx').2
    have E:y=x:=(fresh_no_edge cs x hfr (x,y) hxy).mp rfl
    have H:=hs (x,y) hxy
    rw [E] at H
    exact (lt_irrefl _) H
  have H:=Finset.card_le_card HT
  rw [hT,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,freeKeys_card] at H
  have ht:(touched cs).card≤m:=by
    have H:=Finset.card_le_card (Finset.subset_univ (touched cs))
    simpa using H
  omega

def progress {m : Nat} (cs : State m) : Nat := min (touched cs).card (m/8)

theorem progress_leaf {m : Nat} (hm:32≤m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct (medianKey (m:=m) (by omega :3≤m)) (some r) cs (.leaf w))
    (hf:∃ B,feasible (medianKey (m:=m) (by omega :3≤m)) r B cs) :
    progress cs=m/8 := by
  exact min_eq_right (leaf_touched hm r cs w hc hf)

theorem touched_step {m : Nat} (cs : State m) (a b : Key m) (hne:a≠b) :
    touched ((a,b)::cs)=insert (pairOf a) (insert (pairOf b) (touched cs)) := by
  simp [touched,hne]

theorem progress_step {m : Nat} (cs : State m) (a b : Key m) (hne:a≠b) :
    progress ((a,b)::cs) ≤ progress cs+2 := by
  have h1:=Finset.card_insert_le (pairOf a) (insert (pairOf b) (touched cs))
  have h2:=Finset.card_insert_le (pairOf b) (touched cs)
  unfold progress
  rw [touched_step cs a b hne]
  omega

theorem progress_same {m : Nat} (cs : State m) (a b : Key m) (hne:a≠b)
    (h:(m/8≤(touched cs).card) ∨ (pairOf a∈touched cs ∧ pairOf b∈touched cs)) :
    progress ((a,b)::cs)=progress cs := by
  unfold progress
  rw [touched_step cs a b hne]
  rcases h with h|h
  · have H: (touched cs).card≤(insert (pairOf a) (insert (pairOf b) (touched cs))).card:=
      Finset.card_le_card ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    rw [min_eq_right h,min_eq_right (h.trans H)]
  · rw [Finset.insert_eq_of_mem h.2,Finset.insert_eq_of_mem h.1]

theorem child_yes {m : Nat} (k : Key m) (r : Nat) (cs : State m) (a b : Key m) (y n : Tree m)
    (hc : Correct k (some r) cs (.ask a b y n)) :
    Correct k (some r) ((a,b)::cs) y := by
  intro p hp hs
  have H:=hs (a,b) (by simp)
  have H':Respects p cs:=fun c hc=>hs c (by simp [hc])
  simpa [eval,H] using hc p hp H'

theorem child_no {m : Nat} (k : Key m) (r : Nat) (cs : State m) (a b : Key m) (y n : Tree m)
    (hc : Correct k (some r) cs (.ask a b y n)) :
    Correct k (some r) ((b,a)::cs) n := by
  intro p hp hs
  have H:=hs (b,a) (by simp)
  have H':Respects p cs:=fun c hc=>hs c (by simp [hc])
  simpa [eval,not_lt_of_ge (le_of_lt H)] using hc p hp H'

theorem child_self {m : Nat} (k : Key m) (r : Nat) (cs : State m) (a : Key m) (y n : Tree m)
    (hc : Correct k (some r) cs (.ask a a y n)) :
    Correct k (some r) cs n := by
  intro p hp hs
  simpa [eval] using hc p hp hs

theorem choose_generic {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (a b : Key m) (hne:a≠b) :
    potential k r cs ≤ 2*potential k r ((a,b)::cs) ∨
    potential k r cs ≤ 2*potential k r ((b,a)::cs) := by
  have H:=potential_branches k r cs a b hne
  omega

theorem choose_fresh {m : Nat} (hm:32≤m) (cs : State m) (a b : Key m) (hne:a≠b)
    (hfr:pairOf a∉touched cs ∨ pairOf b∉touched cs) (ht:(touched cs).card<m/8) :
    let k:=medianKey (m:=m) (by omega :3≤m)
    let r:=(m+1)/4
    9*potential k r cs ≤ 16*potential k r ((a,b)::cs) ∨
      9*potential k r cs ≤ 16*potential k r ((b,a)::cs) := by
  rcases hfr with ha|hb
  · exact (fresh_gain hm cs b a (Ne.symm hne) ha (le_of_lt ht)).symm
  · exact fresh_gain hm cs a b hne hb (le_of_lt ht)

#print axioms leaf_touched
#print axioms progress_step
#print axioms choose_fresh
end MatchingCount.WeightedLower

