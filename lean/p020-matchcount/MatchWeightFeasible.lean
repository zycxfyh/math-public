import MatchWeightRep
namespace MatchingCount.WeightedLower
open DenseLeaf FullPair

def feasible {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m)) (cs : State m) : Prop :=
  ∃ p : Order m, family k (some r) B p ∧ Respects p cs

theorem feasible_mono {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (a b : Key m)
    (h:feasible k r B ((a,b)::cs)) : feasible k r B cs := by
  obtain ⟨p,hp,hs⟩:=h
  exact ⟨p,hp,fun c hc=>hs c (by simp [hc])⟩

def priorityKey {m : Nat} (p : Order m) (B A : Finset (Key m)) (x : Key m) : Nat :=
  (if x∈B then 0 else 4*m)+(if x∈A then 0 else 2*m)+(p x).val

theorem prio_inj {m : Nat} (p : Order m) (hi:Function.Injective p) (B A : Finset (Key m)) :
    Function.Injective (priorityKey p B A) := by
  intro a b h
  have ha:=(p a).isLt
  have hb:=(p b).isLt
  apply hi
  apply Fin.ext
  unfold priorityKey at h
  split_ifs at h <;> omega

theorem prio_cross {m : Nat} (p : Order m) (B A : Finset (Key m)) (x y : Key m)
    (hx:x∈B) (hy:y∉B) :
    priorityKey p B A x < priorityKey p B A y := by
  have h1:=(p x).isLt
  have h2:=(p y).isLt
  simp only [priorityKey,hx,hy,if_true,if_false]
  split_ifs <;> omega

theorem prio_same {m : Nat} (p : Order m) (B A : Finset (Key m)) (x y : Key m)
    (hB : x∈B ↔ y∈B) (hA : x∈A ↔ y∈A) (h:p x<p y) :
    priorityKey p B A x<priorityKey p B A y := by
  have hv : (p x).val<(p y).val:=h
  unfold priorityKey
  by_cases xb:x∈B <;> by_cases yb:y∈B <;> by_cases xa:x∈A <;> by_cases ya:y∈A <;>
    simp_all <;> omega

theorem prio_before {m : Nat} (p : Order m) (B A : Finset (Key m)) (x y : Key m)
    (hB : x∈B ↔ y∈B) (hx:x∈A) (hy:y∉A) :
    priorityKey p B A x<priorityKey p B A y := by
  have hv:=(p x).isLt
  unfold priorityKey
  by_cases xb:x∈B <;> by_cases yb:y∈B <;> simp_all <;> omega

theorem rank_top_cross {m : Nat} (B : Finset (Key m)) (k : Key m)
    (hB:B.card=k.val+1) (f : Key m→Nat)
    (h:∀ x∈B,∀ y∉B,f x<f y) :
    top (rankOrder f) k=B := by
  ext x
  simp only [top,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hx:x∈B
  · simp only [hx,iff_true]
    have hs : beforeSet f x ⊆ B.erase x := by
      intro j hj
      have hlt:f j<f x:=(Finset.mem_filter.mp hj).2
      refine Finset.mem_erase.mpr ⟨?_,?_⟩
      · intro he; subst j; exact (lt_irrefl _) hlt
      · by_contra hn
        exact (not_lt_of_ge (le_of_lt (h x hx j hn))) hlt
    have H:=Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hx,hB] at H
    change (beforeSet f x).card≤k.val
    omega
  · simp only [hx,iff_false]
    have hs : B⊆beforeSet f x := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j hj x hx⟩
    have H:=Finset.card_le_card hs
    rw [hB] at H
    change ¬ (beforeSet f x).card≤k.val
    omega

theorem prio_realize {m : Nat} (k : Key m) (r : Nat) (B A : Finset (Key m))
    (cs : State m) (p : Order m) (hp : family k (some r) B p) (hs : Respects p cs)
    (hA : ∀ c∈cs, (c.1∈B ↔ c.2∈B) → (c.1∈A ↔ c.2∈A)) :
    family k (some r) B (rankOrder (priorityKey p B A)) ∧
      Respects (rankOrder (priorityKey p B A)) cs := by
  have hB:B.card=k.val+1:=by rw [← hp.2,top_card p hp.1.1]
  have ht:=rank_top_cross B k hB (priorityKey p B A) (fun x hx y hy=>prio_cross p B A x y hx hy)
  have hl : Legal k (some r) (rankOrder (priorityKey p B A)) := by
    refine ⟨rankOrder_inj _ (prio_inj p hp.1.1 B A),?_⟩
    change pairCount _ k=r
    rw [pairCount_top,ht,← hp.2,← pairCount_top]
    exact hp.1.2
  refine ⟨⟨hl,ht⟩,?_⟩
  intro c hc
  apply (rankOrder_lt (priorityKey p B A) c.1 c.2).mpr
  by_cases hh:c.1∈B ↔ c.2∈B
  · exact prio_same p B A _ _ hh (hA c hc hh) (hs c hc)
  · have h1 : c.1∈B := by
      by_contra hn
      have h2:c.2∈B := by tauto
      have h2':p c.2≤k := by
        simp only [← hp.2,top,Finset.mem_filter,Finset.mem_univ,true_and] at h2
        exact h2
      have h1':k<p c.1 := by
        simp only [← hp.2,top,Finset.mem_filter,Finset.mem_univ,true_and] at hn
        exact lt_of_not_ge hn
      exact (not_lt_of_ge (h2'.trans (le_of_lt h1'))) (hs c hc)
    have h2:c.2∉B:=by tauto
    exact prio_cross p B A _ _ h1 h2

theorem comp_orient {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (a b : Key m) (ha:a∈B) (hb:b∈B)
    (hd:reps B cs a≠reps B cs b) (hf:feasible k r B cs) :
    feasible k r B ((a,b)::cs) := by
  obtain ⟨p,hp,hs⟩:=hf
  let A:=B.filter fun x=>reps B cs x=reps B cs a
  have H:=prio_realize k r B A cs p hp hs (by
    intro c hc hh
    by_cases h:c.1∈B
    · have h2:=hh.mp h
      have he:=reps_edges B cs c hc h h2
      simp [A,h,h2,he]
    · have h2:c.2∉B:=fun h2=>h (hh.mpr h2)
      simp [A,h,h2])
  refine ⟨rankOrder (priorityKey p B A),H.1,?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · apply (rankOrder_lt _ _ _).mpr
    apply prio_before p B A _ _ (by simp [ha,hb])
    · simp [A,ha]
    · simp [A,hb,Ne.symm hd]
  · exact H.2 c hc

theorem cross_orient {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (a b : Key m) (ha:a∈B) (hb:b∉B)
    (hf:feasible k r B cs) : feasible k r B ((a,b)::cs) := by
  obtain ⟨p,hp,hs⟩:=hf
  have h1:p a≤k:=by simp only [← hp.2,top,Finset.mem_filter,Finset.mem_univ,true_and] at ha; exact ha
  have h2:k<p b:=by simp only [← hp.2,top,Finset.mem_filter,Finset.mem_univ,true_and] at hb; exact lt_of_not_ge hb
  refine ⟨p,hp,?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact h1.trans_lt h2
  · exact hs c hc

theorem cross_impossible {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (a b : Key m) (ha:a∉B) (hb:b∈B) :
    ¬ feasible k r B ((a,b)::cs) := by
  rintro ⟨p,hp,hs⟩
  have h1:k<p a:=by simp only [← hp.2,top,Finset.mem_filter,Finset.mem_univ,true_and] at ha; exact lt_of_not_ge ha
  have h2:p b≤k:=by simp only [← hp.2,top,Finset.mem_filter,Finset.mem_univ,true_and] at hb; exact hb
  exact (not_lt_of_ge (h2.trans (le_of_lt h1))) (hs (a,b) (by simp))

theorem fresh_no_edge {m : Nat} (cs : State m) (y : Key m)
    (hy:pairOf y∉touched cs) (c:Constraint m) (hc:c∈cs) :
    c.1=y ↔ c.2=y := by
  induction cs with
  | nil => contradiction
  | cons z zs ih =>
    by_cases he:z.1=z.2
    · have htail:pairOf y∉touched zs:=by simpa [touched,he] using hy
      rcases List.mem_cons.mp hc with rfl|hc
      · rw [he]
      · exact ih htail hc
    · have htail:pairOf y∉touched zs:=by
        intro H; exact hy (by simp [touched,he,H])
      rcases List.mem_cons.mp hc with rfl|hc
      · have H1:c.1≠y:=by intro H; exact hy (by simp [touched,he,← H])
        have H2:c.2≠y:=by intro H; exact hy (by simp [touched,he,← H])
        simp [H1,H2]
      · exact ih htail hc

theorem fresh_out_orient {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (x y : Key m) (hx:x∉B) (hy:y∉B) (hne:x≠y)
    (hfresh:pairOf y∉touched cs) (hf:feasible k r B cs) :
    feasible k r B ((x,y)::cs) ∧ feasible k r B ((y,x)::cs) := by
  obtain ⟨p,hp,hs⟩:=hf
  let A:Finset (Key m):=Finset.univ.erase y
  let A':Finset (Key m):={y}
  have HA := prio_realize k r B A cs p hp hs (by
    intro c hc hh
    have H:=fresh_no_edge cs y hfresh c hc
    simp only [A,Finset.mem_erase,Finset.mem_univ,and_true]
    exact not_congr H)
  have HA' := prio_realize k r B A' cs p hp hs (by
    intro c hc hh
    simpa [A'] using fresh_no_edge cs y hfresh c hc)
  constructor
  · refine ⟨rankOrder (priorityKey p B A),HA.1,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · apply (rankOrder_lt _ _ _).mpr
      exact prio_before p B A _ _ (by simp [hx,hy]) (by simp [A,hne]) (by simp [A])
    · exact HA.2 c hc
  · refine ⟨rankOrder (priorityKey p B A'),HA'.1,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · apply (rankOrder_lt _ _ _).mpr
      exact prio_before p B A' _ _ (by simp [hx,hy]) (by simp [A']) (by simp [A',hne])
    · exact HA'.2 c hc

#print axioms prio_realize
#print axioms comp_orient
#print axioms fresh_out_orient
end MatchingCount.WeightedLower

