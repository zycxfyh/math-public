import MatchFullSemantic
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero

inductive PartTree (m : Nat) where
  | leaf (w : Fin m) (s : Finset (Fin m))
  | ask (a b : Fin m) (yes no : PartTree m)

def partEval {m : Nat} (p : Fin m → Key m) : PartTree m → Fin m × Finset (Fin m)
  | .leaf w s => (w,s)
  | .ask a b y n => if p a<p b then partEval p y else partEval p n

def partCost {m : Nat} (p : Fin m → Key m) : PartTree m → Nat
  | .leaf _ _ => 0
  | .ask a b y n => (if p a<p b then partCost p y else partCost p n)+1

def PartCorrect {m r : Nat} (t : PartTree m) : Prop :=
  ∀ p : Fin m → Key m, Function.Injective p →
    let (w,s):=partEval p t
    s.card=r ∧ w∈s ∧ (∀ j∈s,p j≤p w) ∧ (∀ j∉s,p w<p j)

def scanMax {m : Nat} (a : Key m) : List (Key m) → Tree m
  | [] => .leaf a
  | b::rest => .ask a b (scanMax b rest) (scanMax a rest)

theorem scanMax_cost {m : Nat} (p : Order m) (a : Key m) (xs : List (Key m)) :
    actualCost p (scanMax a xs)=xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih => by_cases h:p a<p b <;> simp [scanMax,actualCost,h,ih]

theorem scanMax_spec {m : Nat} (p : Order m) (a : Key m) (xs : List (Key m)) :
    eval p (scanMax a xs)∈a::xs ∧ ∀ x∈a::xs,p x≤p (eval p (scanMax a xs)) := by
  induction xs generalizing a with
  | nil => simp [scanMax,eval]
  | cons b rest ih =>
    by_cases h:p a<p b
    · have hh:=ih b
      simp only [scanMax,eval,h,ite_true]
      refine ⟨List.mem_cons_of_mem _ hh.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he|he
      · subst x;exact (le_of_lt h).trans (hh.2 b (by simp))
      · exact hh.2 x he
    · have hh:=ih a
      simp only [scanMax,eval,h,ite_false]
      refine ⟨?_,?_⟩
      · rcases List.mem_cons.mp hh.1 with he|he
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      · intro x hx
        rcases List.mem_cons.mp hx with he|he
        · subst x;exact hh.2 a (by simp)
        · rcases List.mem_cons.mp he with he|he
          · subst x;exact (le_of_not_gt h).trans (hh.2 a (by simp))
          · exact hh.2 x (List.mem_cons_of_mem _ he)

def listed {m : Nat} (s : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter fun j=>j∈s
theorem listed_mem {m : Nat} (s : Finset (Fin m)) (j : Fin m) :
    j∈listed s ↔ j∈s := by simp [listed]
theorem listed_length {m : Nat} (s : Finset (Fin m)) : (listed s).length=s.card := by
  have hset:(listed s).toFinset=s:=by ext j;simp [listed_mem]
  have hnd:(listed s).Nodup:=(List.nodup_finRange m).filter _
  have hc:=List.toFinset_card_of_nodup hnd
  rw [hset] at hc
  exact hc.symm

def liftFull {m : Nat} : PartTree m → Tree m
  | .leaf w s => scanMax (left w) ((listed s).map right)
  | .ask a b y n => .ask (left a) (left b) (liftFull y) (liftFull n)

theorem liftFull_cost {m : Nat} (p : Order m) (t : PartTree m) :
    actualCost p (liftFull t)=partCost (p∘left) t+(partEval (p∘left) t).2.card := by
  induction t with
  | leaf w s => simp [liftFull,scanMax_cost,partEval,partCost,listed_length]
  | ask a b y n iy inn =>
    by_cases h:p (left a)<p (left b) <;> simp [liftFull,actualCost,partCost,partEval,Function.comp_def,h,iy,inn] <;> omega

theorem liftFull_eval {m : Nat} (p : Order m) (t : PartTree m) :
    eval p (liftFull t)=eval p (scanMax (left (partEval (p∘left) t).1) ((listed (partEval (p∘left) t).2).map right)) := by
  induction t with
  | leaf w s => rfl
  | ask a b y n iy inn => by_cases h:p (left a)<p (left b) <;> simp [liftFull,eval,partEval,Function.comp_def,h,iy,inn]

theorem cert_set_eq {m r : Nat} (hr : 0<r) (hm : r≤m) (p : Order m)
    (hp : Legal (fullTarget hr hm) (some r) p) (w : Fin m) (s : Finset (Fin m))
    (hc : s.card=r) (hw : w∈s) (hle : ∀ j∈s,p (left j)≤p (left w)) (hgt : ∀ j∉s,p (left w)<p (left j)) :
    s=fullPairs hr hm p := by
  have hf:(fullPairs hr hm p).card=r:=hp.2
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    by_contra hn
    have he : ¬ fullPairs hr hm p ⊆ s := by
      intro hs
      have hh:=Finset.eq_of_subset_of_card_le hs (by omega : s.card≤(fullPairs hr hm p).card)
      exact hn (hh.symm ▸ hj)
    obtain ⟨i,hi,hni⟩:=Finset.not_subset.mp he
    have htopi:=((top_pair_iff hr hm p hp (left i)).mpr (by simpa only [pairOf_left] using hi))
    have htopj:=((top_pair_iff hr hm p hp (left j)).not.mpr (by simpa only [pairOf_left] using hn))
    exact htopj ((hle j hj).trans ((le_of_lt (hgt i hni)).trans htopi))
  · omega

theorem liftFull_correct {m r : Nat} (hr : 0<r) (hm : r≤m) (t : PartTree m)
    (hc : PartCorrect (r:=r) t) : Correct (fullTarget hr hm) (some r) [] (liftFull t) := by
  intro p hp _
  let w:=(partEval (p∘left) t).1
  let s:=(partEval (p∘left) t).2
  have hl:Function.Injective (left : Fin m→Key m):=(leftEmb m).injective
  obtain ⟨hcard,hw,hle,hgt⟩:=hc (p∘left) (hp.1.comp hl)
  have hs:s=fullPairs hr hm p:=cert_set_eq hr hm p hp w s hcard hw hle hgt
  have htopw:= (top_pair_iff hr hm p hp (left w)).mpr (by rw [pairOf_left,←hs];exact hw)
  have he:=scanMax_spec p (left w) ((listed s).map right)
  rw [liftFull_eval]
  change p (eval p (scanMax (left w) ((listed s).map right)))=fullTarget hr hm
  have htop : p (eval p (scanMax (left w) ((listed s).map right)))≤fullTarget hr hm := by
    rcases List.mem_cons.mp he.1 with h|h
    · rw [h];exact htopw
    · obtain ⟨j,hj,hj'⟩:=List.mem_map.mp h
      rw [←hj'];apply (top_pair_iff hr hm p hp (right j)).mpr
      rw [pairOf_right,←hs];exact (listed_mem _ _).mp hj
  obtain ⟨x,hx⟩:=(Finite.surjective_of_injective hp.1) (fullTarget hr hm)
  have hxpair:pairOf x∈s:=by rw [hs];exact (top_pair_iff hr hm p hp x).mp (le_of_eq hx)
  have hmax := he.2
  have hle' : p x≤p (eval p (scanMax (left w) ((listed s).map right))) := by
    rcases pair_same x with h|h
    · rw [h]
      exact (hle (pairOf x) hxpair).trans (hmax (left w) (by simp))
    · rw [h]
      exact hmax _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,(listed_mem _ _).mpr hxpair,rfl⟩))
  rw [hx] at hle'
  exact le_antisymm htop hle'

theorem full_pair_upper_reduction {m r : Nat} (hr : 0<r) (hm : r≤m) (t : PartTree m)
    (hc : PartCorrect (r:=r) t) (C : Nat) (hcost : ∀ p : Fin m→Key m, Function.Injective p → partCost p t≤C) :
    ∃ T : Tree m, Correct (fullTarget hr hm) (some r) [] T ∧
      ∀ p, Legal (fullTarget hr hm) (some r) p → actualCost p T≤C+r := by
  refine ⟨liftFull t,liftFull_correct hr hm t hc,?_⟩
  intro p hp
  have hi:=hp.1.comp (leftEmb m).injective
  have hcard: (partEval (p∘left) t).2.card=r:=(hc (p∘left) hi).1
  rw [liftFull_cost,hcard]
  exact Nat.add_le_add_right (hcost _ hi) _
#print axioms full_pair_upper_reduction
end MatchingCount.FullPair
