import MatchExactZeroTransition
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

-- This branching function is the same weighted-undefeated rule, expressed
-- using separate certified transition helpers.
def certifiedStep {m : Nat} (s : Contest m) (a b : Key m) : Bool × Contest m :=
  if a=b then (false,selfAdvance s)
  else if a∈s.roots then
    if b∈s.roots then
      if s.weight b≤s.weight a then (true,firstAdvance s a b) else (false,firstAdvance s b a)
    else (true,extraAdvance s (promote s.ranks a 0 (by omega)) a b)
  else if b∈s.roots then (false,extraAdvance s (promote s.ranks b 0 (by omega)) b a)
  else if s.ranks a<s.ranks b then (true,extraAdvance s s.ranks a b)
  else (false,extraAdvance s s.ranks b a)

def StepSound {m : Nat} (s : Contest m) (a b : Key m) (next : Bool × Contest m) : Prop :=
  Valid next.2 ∧ next.2.comparisons=s.comparisons+1 ∧
  ∀ q : Order m, Respects q next.2.edges → Respects q s.edges ∧ (q a<q b ↔ next.1=true)

theorem promoted_less {m : Nat} (p : Order m) (hi : Function.Injective p) (a b : Key m) (h : a≠b) :
    promote p a 0 (by omega) a < promote p a 0 (by omega) b := by
  have h0:=promote_pos p a 0 (by omega)
  have hi' := promote_inj p hi a 0 (by omega)
  have hne : (promote p a 0 (by omega) b).val≠0 := fun he=>h (hi' (Fin.ext (h0.trans he.symm)))
  change (promote p a 0 (by omega) a).val<(promote p a 0 (by omega) b).val
  omega

theorem extra_root_valid {m : Nat} (s : Contest m) (hs : Valid s) (w l : Key m)
    (hw:w∈s.roots) (hl:l∉s.roots) (hne:w≠l) :
    Valid (extraAdvance s (promote s.ranks w 0 (by omega)) w l) :=
  extra_valid s hs _ (promote_inj s.ranks hs.1 w 0 _) (promote_root_respects s.ranks hs.1 s.edges hs.2.1 w (hs.2.2.2.1 w hw))
    w l (promoted_less s.ranks hs.1 w l hne) hl

theorem sound_true {m : Nat} (s s' : Contest m) (a b : Key m)
    (hv:Valid s') (hc:s'.comparisons=s.comparisons+1) (he:s'.edges=(a,b)::s.edges) :
    StepSound s a b (true,s') := by
  refine ⟨hv,hc,?_⟩
  intro q hq
  rw [he] at hq
  exact ⟨fun e hm=>hq e (List.mem_cons_of_mem _ hm),by have h:=hq (a,b) (by simp); simpa [h]⟩

theorem sound_false {m : Nat} (s s' : Contest m) (a b : Key m)
    (hv:Valid s') (hc:s'.comparisons=s.comparisons+1) (he:s'.edges=(b,a)::s.edges) :
    StepSound s a b (false,s') := by
  refine ⟨hv,hc,?_⟩
  intro q hq
  rw [he] at hq
  have hh:=hq (b,a) (by simp)
  exact ⟨fun e hm=>hq e (List.mem_cons_of_mem _ hm),by simp [not_lt_of_ge (le_of_lt hh)]⟩

theorem certifiedStep_sound {m : Nat} (s : Contest m) (hs : Valid s) (a b : Key m) :
    StepSound s a b (certifiedStep s a b) := by
  unfold certifiedStep
  by_cases he:a=b
  · subst b
    simp only [ite_true]
    exact ⟨self_valid s hs,rfl,fun q hq=>⟨hq,by simp⟩⟩
  · simp only [he,ite_false]
    by_cases ha:a∈s.roots
    · simp only [ha,ite_true]
      by_cases hb:b∈s.roots
      · simp only [hb,ite_true]
        by_cases h:s.weight b≤s.weight a
        · simp only [h,ite_true]
          exact sound_true _ _ _ _ (first_valid s hs a b ha hb he h) rfl rfl
        · simp only [h,ite_false]
          exact sound_false _ _ _ _ (first_valid s hs b a hb ha (Ne.symm he) (by omega)) rfl rfl
      · simp only [hb,ite_false]
        exact sound_true _ _ _ _ (extra_root_valid s hs a b ha hb he) rfl rfl
    · simp only [ha,ite_false]
      by_cases hb:b∈s.roots
      · simp only [hb,ite_true]
        exact sound_false _ _ _ _ (extra_root_valid s hs b a hb ha (Ne.symm he)) rfl rfl
      · simp only [hb,ite_false]
        by_cases hab:s.ranks a<s.ranks b
        · simp only [hab,ite_true]
          exact sound_true _ _ _ _ (extra_valid s hs _ hs.1 hs.2.1 a b hab hb) rfl rfl
        · simp only [hab,ite_false]
          have hba:s.ranks b<s.ranks a := lt_of_le_of_ne (le_of_not_gt hab) (fun h=>he (hs.1 h.symm))
          exact sound_false _ _ _ _ (extra_valid s hs _ hs.1 hs.2.1 b a hba ha) rfl rfl

theorem valid_short_ambiguous {m L : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (s : Contest m) (hs : Valid s) (hshort:s.comparisons<2*m+L-3) : Ambiguous hm s.edges :=
  short_ambiguous hm hL hshort s.ranks hs.1 s.edges hs.2.1 (prefix_certificate hm s hs)

-- Tree traversal stops immediately before the count threshold; it never
-- asks for a legal completion of an arbitrary longer adversarial trace.
theorem force_prefix {m L : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (t : Tree m) (s : Contest m) (hs : Valid s) (hshort:s.comparisons<2*m+L-3)
    (hc:Correct (target (by omega : 0<m)) (some 0) s.edges t) :
    ∃ p, Legal (target (by omega : 0<m)) (some 0) p ∧ Respects p s.edges ∧
      2*m+L-3≤s.comparisons+actualCost p t := by
  induction t generalizing s with
  | leaf x => exact False.elim (ambiguous_leaf_impossible hm s.edges (valid_short_ambiguous hm hL s hs hshort) x hc)
  | ask a b y n iy inn =>
    let next:=certifiedStep s a b
    have hnext:=certifiedStep_sound s hs a b
    change StepSound s a b next at hnext
    obtain ⟨hv,hcount,hbranch⟩:=hnext
    by_cases hn:next.2.comparisons<2*m+L-3
    · cases hbool:next.1 with
      | false =>
        have hc' : Correct (target (by omega : 0<m)) (some 0) next.2.edges n := by
          intro p hp hpe
          have hb := hbranch p hpe
          have hno : ¬p a<p b := by intro h; have hh:=hb.2.mp h; rw [hbool] at hh; simp at hh
          simpa [eval,hno] using hc p hp hb.1
        obtain ⟨p,hp,hpe,hcost⟩:=inn next.2 hv hn hc'
        have hb:=hbranch p hpe
        have hno : ¬p a<p b := by intro h; have hh:=hb.2.mp h; rw [hbool] at hh; simp at hh
        refine ⟨p,hp,hb.1,?_⟩
        simp only [actualCost,hno,ite_false]
        omega
      | true =>
        have hc' : Correct (target (by omega : 0<m)) (some 0) next.2.edges y := by
          intro p hp hpe
          have hb:=hbranch p hpe
          have hy:=hb.2.mpr hbool
          simpa [eval,hy] using hc p hp hb.1
        obtain ⟨p,hp,hpe,hcost⟩:=iy next.2 hv hn hc'
        have hb:=hbranch p hpe
        have hy:=hb.2.mpr hbool
        refine ⟨p,hp,hb.1,?_⟩
        simp only [actualCost,hy,ite_true]
        omega
    · obtain ⟨x,y,hne,hx,hy⟩:=valid_short_ambiguous hm hL s hs hshort
      obtain ⟨p,hp,hpe,hans⟩:=hx
      refine ⟨p,hp,hpe,?_⟩
      simp only [actualCost]
      split <;> omega

theorem exact_lower_candidate {m L : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L) (t : Tree m)
    (hc : Correct (target (by omega : 0<m)) (some 0) [] t) :
    ∃ p, Legal (target (by omega : 0<m)) (some 0) p ∧ 2*m+L-3≤actualCost p t := by
  have hs : (initial m).comparisons<2*m+L-3 := by simp [initial]; omega
  obtain ⟨p,hp,_,hcost⟩:=force_prefix hm hL t (initial m) initial_valid hs hc
  exact ⟨p,hp,by simpa [initial] using hcost⟩

#print axioms certifiedStep_sound
#print axioms force_prefix
#print axioms exact_lower_candidate
end MatchingCount.RankTwo.AnnZero.ExactCandidate
