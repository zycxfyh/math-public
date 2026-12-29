import MatchWeightGeneralGain
namespace MatchingCount.DenseMode
open DenseLeaf WeightedLower

theorem selected_pair_set {m : Nat} (B : Finset (Key m)) :
    B.image pairOf=leftSet B∪rightSet B := by
  ext i
  constructor
  · intro h
    obtain ⟨x,hx,hxi⟩:=Finset.mem_image.mp h
    rcases pair_same x with h|h
    · have he:x=left i:=h.trans (congrArg left hxi)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hx⟩))
    · have he:x=right i:=h.trans (congrArg right hxi)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hx⟩))
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact Finset.mem_image.mpr ⟨left i,(Finset.mem_filter.mp h).2,pairOf_left i⟩
    · exact Finset.mem_image.mpr ⟨right i,(Finset.mem_filter.mp h).2,pairOf_right i⟩

theorem selected_pair_card {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (hB:B∈legalSets k r) :
    (B.image pairOf).card=k.val+1-r := by
  have hcard:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
  have hR:(fullPairs B).card=r:=(Finset.mem_filter.mp hB).2
  have hS:=sideSets_card B
  have hU:=Finset.card_union_add_card_inter (leftSet B) (rightSet B)
  rw [← full_inter,hR,hS,hcard] at hU
  rw [selected_pair_set]
  omega

theorem leaf_touched_general {m : Nat} (k : Key m) (hk:2≤k.val+1) (r : Nat)
    (cs : State m) (w : Key m) (hc:Correct k (some r) cs (.leaf w))
    (hf:∃ B,feasible k r B cs) : k.val+1-r≤(touched cs).card := by
  obtain ⟨B,hB⟩:=hf
  have hleg:=feasible_legalSet k r B cs hB
  obtain ⟨p,hp,hs⟩:=hB
  have hcard:B.card=k.val+1:=by rw [← hp.2,top_card p hp.1.1]
  have hConn:∀ x∈B,reps B cs x=reps B cs w:=by
    rw [← hp.2]
    exact leaf_connected k r cs w hc p hp.1 hs
  have H:B.image pairOf⊆touched cs:=by
    intro j hj
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hj
    by_contra hn
    have Hrep:=fresh_rep B cs x hn
    have Hx:=hConn x hx
    have hsame:∀ y∈B,y=x:=by
      intro y hy
      apply Hrep.2
      rw [hConn y hy,← Hx,Hrep.1]
    obtain ⟨a,b,ha,hb,hab⟩:=Finset.one_lt_card_iff.mp (by omega :1<B.card)
    exact hab ((hsame a ha).trans (hsame b hb).symm)
  have HC:=Finset.card_le_card H
  rw [selected_pair_card k r B hleg] at HC
  exact HC

def progressAt {m : Nat} (T : Nat) (cs : State m) : Nat :=
  min (touched cs).card T

theorem progressAt_step {m : Nat} (T : Nat) (cs : State m) (a b : Key m) (hne:a≠b) :
    progressAt T ((a,b)::cs)≤progressAt T cs+2 := by
  have h1:=Finset.card_insert_le (pairOf a) (insert (pairOf b) (touched cs))
  have h2:=Finset.card_insert_le (pairOf b) (touched cs)
  unfold progressAt
  rw [touched_step cs a b hne]
  omega

theorem progressAt_same {m : Nat} (T : Nat) (cs : State m) (a b : Key m) (hne:a≠b)
    (h:T≤(touched cs).card ∨ (pairOf a∈touched cs ∧ pairOf b∈touched cs)) :
    progressAt T ((a,b)::cs)=progressAt T cs := by
  unfold progressAt
  rw [touched_step cs a b hne]
  rcases h with h|h
  · have H:(touched cs).card≤(insert (pairOf a) (insert (pairOf b) (touched cs))).card:=
      Finset.card_le_card ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    rw [min_eq_right h,min_eq_right (h.trans H)]
  · rw [Finset.insert_eq_of_mem h.2,Finset.insert_eq_of_mem h.1]

-- Parameterized original comparison-tree adversary. No change to earlier median artifact.
theorem adversaryAt {m : Nat} (k : Key m) (r T : Nat)
    (hLeaf:∀ cs w,Correct k (some r) cs (.leaf w)→(∃ B,feasible k r B cs)→T≤(touched cs).card)
    (hFresh:∀ cs (a b : Key m),a≠b→ (touched cs).card<T→
      (pairOf a∉touched cs∨pairOf b∉touched cs)→
      9*potential k r cs≤16*potential k r ((a,b)::cs)∨9*potential k r cs≤16*potential k r ((b,a)::cs))
    (cs : State m) (t : Tree m) (hc:Correct k (some r) cs t) (hp:0<potential k r cs) :
    ∃ p : Order m,Legal k (some r) p ∧ Respects p cs ∧ ∃ f:Nat,
      T≤progressAt T cs+2*f ∧ potential k r cs*9^f≤2^(actualCost p t)*8^f := by
  induction t generalizing cs with
  | leaf w =>
    have hf:=potential_pos_feasible k r cs hp
    have H1:=leaf_potential_one k r cs w hc hf
    have H2:progressAt T cs=T:=min_eq_right (hLeaf cs w hc hf)
    obtain ⟨B,p,hp,hs⟩:=hf
    exact ⟨p,hp.1,hs,0,by simp [H2],by simp [H1,actualCost]⟩
  | ask a b y n iy inn =>
    by_cases he:a=b
    · subst b
      obtain ⟨p,hp,hs,f,hf,hW⟩:=inn cs (child_self k r cs a y n hc) hp
      refine ⟨p,hp,hs,f,hf,?_⟩
      have H:potential k r cs≤2*potential k r cs:=by omega
      simpa [actualCost] using plain_join _ _ _ _ H hW
    · by_cases hfr : (touched cs).card<T ∧ (pairOf a∉touched cs∨pairOf b∉touched cs)
      · rcases hFresh cs a b he hfr.1 hfr.2 with H|H
        · have Hpos:0<potential k r ((a,b)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=iy ((a,b)::cs) (child_yes k r cs a b y n hc) Hpos
          have Hstep:=progressAt_step T cs a b he
          have Hdir:=hs (a,b) (by simp)
          exact ⟨p,hp,fun c hc=>hs c (by simp [hc]),f+1,by omega,
            by simpa [actualCost,Hdir] using gain_join _ _ _ _ H hW⟩
        · have Hpos:0<potential k r ((b,a)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=inn ((b,a)::cs) (child_no k r cs a b y n hc) Hpos
          have Hstep:=progressAt_step T cs b a (Ne.symm he)
          have Hdir:=hs (b,a) (by simp)
          exact ⟨p,hp,fun c hc=>hs c (by simp [hc]),f+1,by omega,
            by simpa [actualCost,not_lt_of_ge (le_of_lt Hdir)] using gain_join _ _ _ _ H hW⟩
      · have hsame : T≤(touched cs).card∨(pairOf a∈touched cs∧pairOf b∈touched cs):=by
          push_neg at hfr
          by_cases H:(touched cs).card<T
          · exact Or.inr (hfr H)
          · exact Or.inl (by omega)
        rcases choose_generic k r cs a b he with H|H
        · have Hpos:0<potential k r ((a,b)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=iy ((a,b)::cs) (child_yes k r cs a b y n hc) Hpos
          have Hstep:=progressAt_same T cs a b he hsame
          have Hdir:=hs (a,b) (by simp)
          exact ⟨p,hp,fun c hc=>hs c (by simp [hc]),f,by omega,
            by simpa [actualCost,Hdir] using plain_join _ _ _ _ H hW⟩
        · have Hpos:0<potential k r ((b,a)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=inn ((b,a)::cs) (child_no k r cs a b y n hc) Hpos
          have hs':T≤(touched cs).card∨(pairOf b∈touched cs∧pairOf a∈touched cs):=by tauto
          have Hstep:=progressAt_same T cs b a (Ne.symm he) hs'
          have Hdir:=hs (b,a) (by simp)
          exact ⟨p,hp,fun c hc=>hs c (by simp [hc]),f,by omega,
            by simpa [actualCost,not_lt_of_ge (le_of_lt Hdir)] using plain_join _ _ _ _ H hW⟩

theorem mode_adversary {m : Nat} (hm:32≤m) (k : Key m) (h2:2≤k.val+1)
    (hk:k.val+1≤m) (cs : State m) (t : Tree m)
    (hc:Correct k (some (mode m (k.val+1))) cs t)
    (hp:0<potential k (mode m (k.val+1)) cs) :
    let r:=mode m (k.val+1)
    let T:=min (m/8) (k.val+1-r)
    ∃ p:Order m,Legal k (some r) p∧Respects p cs∧∃f:Nat,
      T≤progressAt T cs+2*f ∧ potential k r cs*9^f≤2^(actualCost p t)*8^f := by
  let r:=mode m (k.val+1)
  let T:=min (m/8) (k.val+1-r)
  apply adversaryAt k r T _ _ cs t hc hp
  · intro cs w hc hf
    exact (min_le_right _ _).trans (leaf_touched_general k h2 r cs w hc hf)
  · intro cs a b hne ht hfr
    have ht':(touched cs).card≤m/8:=by have H:min (m/8) (k.val+1-r)≤m/8:=min_le_left _ _;omega
    rcases hfr with ha|hb
    · exact (fresh_gain_general hm k hk cs b a (Ne.symm hne) ha ht').symm
    · exact fresh_gain_general hm k hk cs a b hne hb ht'

#print axioms selected_pair_card
#print axioms leaf_touched_general
#print axioms adversaryAt
#print axioms mode_adversary
end MatchingCount.DenseMode

