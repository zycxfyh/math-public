/- Thin checked composition along explicit states, using the already
   verified fixed-arity checker. No new search or graph semantics. -/
import FCSSWSevenTree
namespace FCSSWSevenCert
open FCSSWSeven

deriving instance DecidableEq for State

theorem checked_child_none_intro {q : Option State} {test : State→Bool}
    (h : q=none) : checkedChild q test=true := by simp [h,checkedChild]

theorem checked_child_some_intro {q : Option State} {s : State} {test : State→Bool}
    (h : q=some s) (hc : test s=true) : checkedChild q test=true := by
  simpa only [h,checkedChild] using hc

theorem arc_join_check (s : State) (a b : P7) (f0 f1 f2 r0 r1 r2 : ProofTree)
    (hab : a≠b)
    (hf0 : checkedChild (tryArc s a b 0) (fun q => checkTree q f0)=true)
    (hf1 : checkedChild (tryArc s a b 1) (fun q => checkTree q f1)=true)
    (hf2 : checkedChild (tryArc s a b 2) (fun q => checkTree q f2)=true)
    (hr0 : checkedChild (tryArc s b a 0) (fun q => checkTree q r0)=true)
    (hr1 : checkedChild (tryArc s b a 1) (fun q => checkTree q r1)=true)
    (hr2 : checkedChild (tryArc s b a 2) (fun q => checkTree q r2)=true) :
    checkTree s (.arc a b f0 f1 f2 r0 r1 r2)=true := by
  simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hab,hf0,hf1,hf2,hr0,hr1,hr2⟩

theorem reach_join_check (s : State) (a b : P7) (c0 c1 c2 : ProofTree)
    (hab : b+1≠a)
    (h0 : checkedChild (tryReach s 0 a b) (fun q => checkTree q c0)=true)
    (h1 : checkedChild (tryReach s 1 a b) (fun q => checkTree q c1)=true)
    (h2 : checkedChild (tryReach s 2 a b) (fun q => checkTree q c2)=true) :
    checkTree s (.reach a b c0 c1 c2)=true := by
  simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hab,h0,h1,h2⟩

theorem word_join_check (w : Word) (t : ProofTree) (s : State)
    (h : initWord w=some s) (hc : checkTree s t=true) : checkWord w t=true :=
  checked_child_some_intro h hc

end FCSSWSevenCert
