/- A finite proof tree for the seven-cycle state checker.
   Branch arities are fixed: six actual oriented colours or three
   monochromatic path colours. Rejected updates close a branch; a live
   child must have its own certificate. No solver output is trusted. -/
import FCSSWSevenInit

namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven

inductive ProofTree where
  | dead
  | arc (a b : P7) (f0 f1 f2 r0 r1 r2 : ProofTree)
  | reach (a b : P7) (c0 c1 c2 : ProofTree)
  | cut (r : P7) (d : Nat) (cuts : Cuts)

def checkedChild (q : Option State) (test : State→Bool) : Bool :=
  match q with
  | none => true
  | some s => test s

theorem checked_child_some {q : Option State} {s : State} {test : State→Bool}
    (hq : q=some s) (hc : checkedChild q test=true) : test s=true := by
  simpa only [hq,checkedChild] using hc

def checkTree (s : State) (t : ProofTree) : Bool :=
  match t with
  | .dead => false
  | .arc a b f0 f1 f2 r0 r1 r2 =>
    decide (a≠b) &&
    (checkedChild (tryArc s a b 0) (fun q => checkTree q f0) &&
    (checkedChild (tryArc s a b 1) (fun q => checkTree q f1) &&
    (checkedChild (tryArc s a b 2) (fun q => checkTree q f2) &&
    (checkedChild (tryArc s b a 0) (fun q => checkTree q r0) &&
    (checkedChild (tryArc s b a 1) (fun q => checkTree q r1) &&
     checkedChild (tryArc s b a 2) (fun q => checkTree q r2))))))
  | .reach a b c0 c1 c2 =>
    decide (b+1≠a) &&
    (checkedChild (tryReach s 0 a b) (fun q => checkTree q c0) &&
    (checkedChild (tryReach s 1 a b) (fun q => checkTree q c1) &&
     checkedChild (tryReach s 2 a b) (fun q => checkTree q c2)))
  | .cut r d cuts =>
    if hd : d≤5 then intervalCutOK s r hd cuts else false
termination_by structural t

theorem hue_three : ∀ k : Hue, k=0 ∨ k=1 ∨ k=2 := by decide

/-- Any valid state in an actual strict seven-cycle cannot pass a
    refutation tree. This is soundness only; the checker need not
    find or recognize every impossible state. -/
theorem check_tree_sound {G : Digraph P7} {c : P7→P7→Hue}
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) (t : ProofTree) :
    ∀ s, Valid G c s → checkTree s t=true → False := by
  induction t with
  | dead =>
    intro s _ hc
    simp [checkTree] at hc
  | arc a b f0 f1 f2 r0 r1 r2 if0 if1 if2 ir0 ir1 ir2 =>
    intro s hv hc
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨hab,hf0,hf1,hf2,hr0,hr1,hr2⟩
    have closeArc {x y : P7} {k : Hue} {u : ProofTree}
        (ha : G.Adj x y) (hk : c x y=k)
        (ht : checkedChild (tryArc s x y k) (fun q => checkTree q u)=true)
        (ih : ∀ q, Valid G c q → checkTree q u=true → False) : False := by
      have h := try_arc_actual hT hNR hs hv ha hk
      exact ih _ h.2 (checked_child_some h.1 ht)
    by_cases he : G.Adj a b
    · rcases hue_three (c a b) with h|h|h
      · exact closeArc he h hf0 if0
      · exact closeArc he h hf1 if1
      · exact closeArc he h hf2 if2
    · have he' : G.Adj b a := (hT.2 b a (Ne.symm hab)).mpr he
      rcases hue_three (c b a) with h|h|h
      · exact closeArc he' h hr0 ir0
      · exact closeArc he' h hr1 ir1
      · exact closeArc he' h hr2 ir2
  | reach a b c0 c1 c2 ih0 ih1 ih2 =>
    intro s hv hc
    simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨hprev,h0,h1,h2⟩
    obtain ⟨k,hk⟩ := forward_mono_of_not_prev hT hNR (id:P7→P7)
      Function.injective_id hs a b hprev
    have closeReach {q : Hue} {u : ProofTree}
        (hm : MonoIn G c q a b)
        (ht : checkedChild (tryReach s q a b) (fun x => checkTree x u)=true)
        (ih : ∀ x, Valid G c x → checkTree x u=true → False) : False := by
      have h := try_reach_actual hs hv hm
      exact ih _ h.2 (checked_child_some h.1 ht)
    rcases hue_three k with he|he|he
    · subst k
      exact closeReach hk h0 ih0
    · subst k
      exact closeReach hk h1 ih1
    · subst k
      exact closeReach hk h2 ih2
  | cut r d cuts =>
    intro s hv hc
    by_cases hd : d≤5
    · have hcut : intervalCutOK s r hd cuts=true := by
        simpa [checkTree,hd] using hc
      exact interval_cut_contradiction hT hNR hs hv r hd cuts hcut
    · simp [checkTree,hd] at hc

def checkWord (w : Word) (t : ProofTree) : Bool :=
  checkedChild (initWord w) (fun q => checkTree q t)

theorem word_refuted {G : Digraph P7} {c : P7→P7→Hue}
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) (w : Word)
    (hw : ∀ i, wordAt w i=c i (i+1)) (t : ProofTree)
    (hc : checkWord w t=true) : False := by
  obtain ⟨s,he,hv⟩ := init_word_actual hT hNR hs w hw
  exact check_tree_sound hT hNR hs t s hv (checked_child_some he hc)

end FCSSWSevenCert
