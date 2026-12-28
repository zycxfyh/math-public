import MatchFullPartition
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero

def RepCorrectAt {m r : Nat} (hr : 0<r) (hm : r≤m) (cs : List (RepConstraint m)) (t : SmallTree m) : Prop :=
  ∀ q : Fin m→Fin m, Function.Injective q → obey q cs → q (repEval q t)=repTarget hr hm

noncomputable def chooseSet {m : Nat} (cs : List (RepConstraint m)) (w : Fin m) : Finset (Fin m) := by
  classical
  exact if h:∃ q : Fin m→Fin m, Function.Injective q ∧ obey q cs then
    insert w (beforeSet (fun j=>(Classical.choose h j).val) w) else ∅

noncomputable def annotate {m : Nat} (cs : List (RepConstraint m)) : SmallTree m→PartTree m
  | .leaf w => .leaf w (chooseSet cs w)
  | .ask a b y n => .ask a b (annotate ((a,b,true)::cs) y) (annotate ((a,b,false)::cs) n)

theorem annotate_cost {m : Nat} (p : Fin m→Key m) (cs : List (RepConstraint m)) (t : SmallTree m) :
    partCost p (annotate cs t)=repCost (rankOrder (fun j=>(p j).val)) t := by
  induction t generalizing cs with
  | leaf w => rfl
  | ask a b y n iy inn =>
    have he:rankOrder (fun j=>(p j).val) a<rankOrder (fun j=>(p j).val) b ↔ p a<p b:=rankOrder_lt _ _ _
    by_cases h:p a<p b <;> simp [annotate,partCost,repCost,he,h,iy,inn]

theorem annotate_correct_at {m r : Nat} (hr : 0<r) (hm : r≤m)
    (cs : List (RepConstraint m)) (t : SmallTree m) (hc : RepCorrectAt hr hm cs t)
    (p : Fin m→Key m) (hi : Function.Injective p)
    (hp : obey (rankOrder (fun j=>(p j).val)) cs) :
    let (w,s):=partEval p (annotate cs t)
    s.card=r ∧ w∈s ∧ (∀ j∈s,p j≤p w) ∧ (∀ j∉s,p w<p j) := by
  let q:=rankOrder (fun j=>(p j).val)
  have hqi:Function.Injective q:=rankOrder_inj _ (fun a b h=>hi (Fin.ext h))
  induction t generalizing cs with
  | leaf w =>
    classical
    have hex:∃ q : Fin m→Fin m, Function.Injective q ∧ obey q cs:=⟨q,hqi,hp⟩
    let p₀:=Classical.choose hex
    have hspec:=Classical.choose_spec hex
    have hfix:∀ q : Fin m→Fin m, Function.Injective q → obey q cs → q w=repTarget hr hm:=hc
    have he:=before_set_fixed hr hm cs w hfix p₀ q hspec.1 hqi hspec.2 hp
    have hs:chooseSet cs w=insert w (beforeSet (fun j=>(q j).val) w):=by unfold chooseSet;rw [dif_pos hex,he]
    change (chooseSet cs w).card=r ∧ w∈chooseSet cs w ∧
      (∀ j∈chooseSet cs w,p j≤p w) ∧ (∀ j∉chooseSet cs w,p w<p j)
    rw [hs]
    have hcard := before_card q hqi w
    rw [hfix q hqi hp] at hcard
    have hnot:w∉beforeSet (fun j=>(q j).val) w:=by simp [beforeSet]
    constructor
    · rw [Finset.card_insert_of_notMem hnot,hcard]
      change r-1+1=r
      omega
    · refine ⟨by simp,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with h|h
        · subst j; exact le_rfl
        · have hlt:q j<q w:=(Finset.mem_filter.mp h).2
          exact le_of_lt ((rankOrder_lt (fun i=>(p i).val) j w).mp hlt)
      · intro j hj
        have hne:j≠w:=fun h=>hj (Finset.mem_insert.mpr (Or.inl h))
        have hn:¬q j<q w:=by
          intro h
          exact hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
        have hlt:q w<q j:=lt_of_le_of_ne (le_of_not_gt hn) (fun h=>hne (hqi h.symm))
        exact (rankOrder_lt (fun i=>(p i).val) w j).mp hlt
  | ask a b y n iy inn =>
    have he:q a<q b ↔ p a<p b:=rankOrder_lt _ _ _
    by_cases h:p a<p b
    · have hq:=he.mpr h
      have hp':obey q ((a,b,true)::cs):=by
        intro c hc
        rcases List.mem_cons.mp hc with h|h
        · subst c; exact decide_eq_true hq
        · exact hp c h
      have hc':RepCorrectAt hr hm ((a,b,true)::cs) y:=by
        intro v hv hvs
        have hnew:=of_decide_eq_true (hvs (a,b,true) (by simp))
        have hprev:obey v cs:=fun c h=>hvs c (List.mem_cons_of_mem _ h)
        simpa [repEval,hnew] using hc v hv hprev
      simpa [annotate,partEval,h] using iy ((a,b,true)::cs) hc' hp'
    · have hq:¬q a<q b:=fun hh=>h (he.mp hh)
      have hp':obey q ((a,b,false)::cs):=by
        intro c hc
        rcases List.mem_cons.mp hc with h|h
        · subst c;exact decide_eq_false hq
        · exact hp c h
      have hc':RepCorrectAt hr hm ((a,b,false)::cs) n:=by
        intro v hv hvs
        have hnew:=of_decide_eq_false (hvs (a,b,false) (by simp))
        have hprev:obey v cs:=fun c h=>hvs c (List.mem_cons_of_mem _ h)
        simpa [repEval,hnew] using hc v hv hprev
      simpa [annotate,partEval,h] using inn ((a,b,false)::cs) hc' hp'

theorem annotate_correct {m r : Nat} (hr : 0<r) (hm : r≤m) (t : SmallTree m)
    (hc : RepCorrect hr hm t) : PartCorrect (r:=r) (annotate [] t) := by
  intro p hi
  exact annotate_correct_at hr hm [] t (fun q hq _=>hc q hq) p hi (by simp [obey])

theorem full_pair_selector_upper {m r : Nat} (hr : 0<r) (hm : r≤m)
    (t : SmallTree m) (hc : RepCorrect hr hm t) (C : Nat)
    (hcost : ∀ q : Fin m→Fin m, Function.Injective q → repCost q t≤C) :
    ∃ T : Tree m, Correct (fullTarget hr hm) (some r) [] T ∧
      ∀ p, Legal (fullTarget hr hm) (some r) p → actualCost p T≤C+r := by
  apply full_pair_upper_reduction hr hm (annotate [] t) (annotate_correct hr hm t hc) C
  intro p hi
  rw [annotate_cost]
  exact hcost _ (rankOrder_inj _ (fun a b h=>hi (Fin.ext h)))

#print axioms annotate_correct
#print axioms full_pair_selector_upper
end MatchingCount.FullPair
