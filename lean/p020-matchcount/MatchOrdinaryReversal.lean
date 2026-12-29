import AuditOrdinaryRank2
import IndependentGeneral
namespace MatchingCount.Reversal
open RankTwo RankTwo.AnnZero RankTwo.AnnZero.ExactCandidate

def revKey {m:Nat} (x:Key m) : Key m :=
  ⟨2*m-1-x.val,by have h:=x.isLt;omega⟩

theorem rev_twice {m:Nat} (x:Key m) : revKey (revKey x)=x := by
  apply Fin.ext
  change 2*m-1-(2*m-1-x.val)=x.val
  have h:=x.isLt
  omega

theorem rev_inj {m:Nat} : Function.Injective (@revKey m) := by
  intro x y h
  simpa only [rev_twice] using congrArg revKey h

theorem rev_lt {m:Nat} (x y:Key m) : revKey x<revKey y ↔ y<x := by
  change 2*m-1-x.val < 2*m-1-y.val ↔ y.val<x.val
  have hx:=x.isLt
  have hy:=y.isLt
  omega

def revOrder {m:Nat} (p:Order m) : Order m := fun x=>revKey (p x)

def flipTree {m:Nat} : Tree m→Tree m
  | .leaf x => .leaf x
  | .ask a b y n => .ask b a (flipTree y) (flipTree n)

theorem eval_flip {m:Nat} (p:Order m) (t:Tree m) :
    eval p (flipTree t)=eval (revOrder p) t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn =>
      by_cases h:p b<p a <;> simp [flipTree,eval,revOrder,rev_lt,h,iy,inn]

theorem cost_flip {m:Nat} (p:Order m) (t:Tree m) :
    actualCost p (flipTree t)=actualCost (revOrder p) t := by
  induction t with
  | leaf x => rfl
  | ask a b y n iy inn =>
      by_cases h:p b<p a <;> simp [flipTree,actualCost,revOrder,rev_lt,h,iy,inn]

theorem legal_rev_none {m:Nat} (k:Key m) (p:Order m)
    (hp:Legal k none p) : Legal (revKey k) none (revOrder p) :=
  ⟨rev_inj.comp hp.1,True.intro⟩

theorem correct_flip_none {m:Nat} (k:Key m) (t:Tree m)
    (hc:Correct k none [] t) :
    Correct (revKey k) none [] (flipTree t) := by
  intro p hp _
  have H:=hc (revOrder p) ⟨rev_inj.comp hp.1,True.intro⟩ (by simp [Respects])
  change revKey (p (eval (revOrder p) t))=k at H
  have HH:=congrArg revKey H
  simpa only [rev_twice,eval_flip] using HH

theorem path_exact_reverse {m C:Nat} (k:Key m) (h:PathExact k none C) :
    PathExact (revKey k) none C := by
  obtain ⟨⟨t,hc,hcost⟩,hl⟩:=h
  refine ⟨⟨flipTree t,correct_flip_none k t hc,?_⟩,?_⟩
  · intro p hp
    rw [cost_flip]
    exact hcost (revOrder p) ⟨rev_inj.comp hp.1,True.intro⟩
  · intro s hs hsc
    apply hl (flipTree s)
    · intro p hp
      rw [cost_flip]
      exact hs (revOrder p) (legal_rev_none k p hp)
    · simpa only [rev_twice] using correct_flip_none (revKey k) s hsc

theorem pathExact_ann_transfer {m C:Nat} (k:Key m) (a b:Option Nat)
    (he:∀ p:Order m, Legal k a p ↔ Legal k b p)
    (h:PathExact k a C) : PathExact k b C := by
  obtain ⟨⟨t,hc,hcost⟩,hl⟩:=h
  refine ⟨⟨t,?_,?_⟩,?_⟩
  · intro p hp hs
    exact hc p ((he p).mpr hp) hs
  · intro p hp
    exact hcost p ((he p).mpr hp)
  · intro s hs hsc
    apply hl s
    · intro p hp
      exact hs p ((he p).mp hp)
    · intro p hp hcs
      exact hsc p ((he p).mp hp) hcs

def penTarget {m:Nat} (hm:0<m) : Key m := ⟨2*m-2,by omega⟩

theorem pen_count {m:Nat} (hm:0<m) (p:Order m)
    (hp:Function.Injective p) :
    pairCount p (penTarget hm)=m-1 := by
  let top:Key m:=⟨2*m-1,by omega⟩
  obtain ⟨x,hx⟩:=Finite.surjective_of_injective hp top
  have hb:∀ y:Key m, p y≤penTarget hm ↔ y≠x := by
    intro y
    have hpx:(p x).val=2*m-1:=congrArg Fin.val hx
    have hpy:=(p y).isLt
    constructor
    · intro H He
      subst y
      change (p x).val≤2*m-2 at H
      omega
    · intro H
      have hn:(p y).val≠(p x).val:=fun He=>H (hp (Fin.ext He))
      change (p y).val≤2*m-2
      omega
  have H:(Finset.univ.filter fun j:Fin m=>p (left j)≤penTarget hm ∧ p (right j)≤penTarget hm)=
    Finset.univ.erase (pairOf x) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,hb,and_true]
    constructor
    · intro hh he
      subst j
      rcases pair_same x with h|h
      · exact hh.1 h.symm
      · exact hh.2 h.symm
    · intro hn
      refine ⟨?_,?_⟩
      · intro he
        exact hn (by simpa only [pairOf_left] using congrArg pairOf he)
      · intro he
        exact hn (by simpa only [pairOf_right] using congrArg pairOf he)
  unfold pairCount
  rw [H,Finset.card_erase_of_mem (Finset.mem_univ (pairOf x))]
  simp

theorem pen_legal_iff {m:Nat} (hm:0<m) (p:Order m) :
    Legal (penTarget hm) none p ↔ Legal (penTarget hm) (some (m-1)) p := by
  constructor
  · intro hp
    exact ⟨hp.1,pen_count hm p hp.1⟩
  · intro hp
    exact ⟨hp.1,True.intro⟩

theorem pen_announcement_unique {m:Nat} (hm:0<m) (r:Nat)
    (p:Order m) (hp:Legal (penTarget hm) (some r) p) : r=m-1 :=
  hp.2.symm.trans (pen_count hm p hp.1)

theorem penultimate_exact_no_saving {m d:Nat} (hm:2≤m) (hd:LeastExponent m d) :
    PathExact (penTarget (by omega :0<m)) none (2*m+d-1) ∧
    PathExact (penTarget (by omega :0<m)) (some (m-1)) (2*m+d-1) := by
  have H:=path_exact_reverse (target (by omega :0<m)) (ordinary_rank2_exact hm hd)
  have he : revKey (target (by omega :0<m))=penTarget (by omega :0<m) := by
    apply Fin.ext
    change 2*m-1-1=2*m-2
    omega
  rw [he] at H
  exact ⟨H,pathExact_ann_transfer _ none (some (m-1)) (pen_legal_iff (by omega :0<m)) H⟩

#print axioms path_exact_reverse
#print axioms pen_count
#print axioms pen_announcement_unique
#print axioms penultimate_exact_no_saving
end MatchingCount.Reversal
