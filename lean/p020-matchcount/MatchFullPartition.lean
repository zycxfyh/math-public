import MatchFullUpper
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero

def beforeSet {m : Nat} (f : Fin m→Nat) (x : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun y=>f y<f x

def rankOrder {m : Nat} (f : Fin m→Nat) (x : Fin m) : Fin m :=
  ⟨(beforeSet f x).card,by
    have hsub:beforeSet f x⊆Finset.univ.erase x:=by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro h;subst y
      exact (lt_irrefl _) ((Finset.mem_filter.mp hy).2)
    have h:=Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x)] at h
    simp at h
    have hx:=x.isLt
    omega⟩

theorem rankOrder_lt {m : Nat} (f : Fin m→Nat) (x y : Fin m) :
    rankOrder f x<rankOrder f y ↔ f x<f y := by
  constructor
  · intro h
    by_contra hn
    have hs:beforeSet f y⊆beforeSet f x:=by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hz).2).trans_le (le_of_not_gt hn)⟩
    exact (not_lt_of_ge (Finset.card_le_card hs)) h
  · intro h
    have hs:beforeSet f x⊆beforeSet f y:=by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hz).2).trans h⟩
    have hx:x∈beforeSet f y:=by simp [beforeSet,h]
    have hn:x∉beforeSet f x:=by simp [beforeSet]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,fun he=>hn (he.symm ▸ hx)⟩)

theorem rankOrder_inj {m : Nat} (f : Fin m→Nat) (hi : Function.Injective f) :
    Function.Injective (rankOrder f) := by
  intro a b he
  apply hi
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hh:rankOrder f a<rankOrder f b:=(rankOrder_lt f a b).mpr h
    rw [he] at hh
    exact (lt_irrefl _) hh
  · have hh:rankOrder f b<rankOrder f a:=(rankOrder_lt f b a).mpr h
    rw [he] at hh
    exact (lt_irrefl _) hh

theorem before_card {m : Nat} (q : Fin m→Fin m) (hi : Function.Injective q) (x : Fin m) :
    (beforeSet (fun j=>(q j).val) x).card=(q x).val := by
  let e:Fin m≃Fin m:=Equiv.ofBijective q ⟨hi,Finite.surjective_of_injective hi⟩
  let emb : Fin (q x).val ↪ Fin m := ⟨fun j=>⟨j.val,by have hx:=(q x).isLt;omega⟩,fun a b h=>Fin.ext (congrArg (fun j:Fin m=>j.val) h)⟩
  have he:(beforeSet (fun j=>(q j).val) x).map e.toEmbedding=(Finset.univ : Finset (Fin (q x).val)).map emb:=by
    ext j
    constructor
    · intro hj
      obtain ⟨a,ha,heq⟩:=Finset.mem_map.mp hj
      have hlt: (q a).val<(q x).val := (Finset.mem_filter.mp ha).2
      exact Finset.mem_map.mpr ⟨⟨(q a).val,hlt⟩,Finset.mem_univ _,heq⟩
    · intro hj
      obtain ⟨a,_,ha⟩:=Finset.mem_map.mp hj
      have hlt:j.val<(q x).val:=by rw [←ha];exact a.isLt
      refine Finset.mem_map.mpr ⟨e.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply j⟩
      change (e (e.symm j)).val<(q x).val
      simpa using hlt
  have hh:=congrArg Finset.card he
  simpa using hh

abbrev RepConstraint (m : Nat) := Fin m × Fin m × Bool

def obey {m : Nat} (q : Fin m→Fin m) (cs : List (RepConstraint m)) : Prop :=
  ∀ c∈cs, decide (q c.1<q c.2.1)=c.2.2

-- The union of the two strict-before-w sets is a lower ideal for each
-- comparison edge common to the two completion orders, and w itself can
-- be placed immediately after that union. This constructs a completion
-- with larger rank if their before sets differ.
def joinedValue {m : Nat} (p q : Fin m→Fin m) (w x : Fin m) : Nat :=
  if p x<p w ∨ q x<q w then (p x).val else if x=w then m else m+1+(p x).val

theorem joined_inj {m : Nat} (p q : Fin m→Fin m) (hi : Function.Injective p) (w : Fin m) :
    Function.Injective (joinedValue p q w) := by
  intro a b h
  unfold joinedValue at h
  have ha:=(p a).isLt;have hb:=(p b).isLt
  split_ifs at h <;> (try omega)
  · exact hi (Fin.ext (by omega))
  · exact hi (Fin.ext (by omega))

theorem joined_below {m : Nat} (p q : Fin m→Fin m) (w x : Fin m) :
    joinedValue p q w x < joinedValue p q w w ↔ p x<p w ∨ q x<q w := by
  have hx:=(p x).isLt
  simp only [joinedValue,lt_self_iff_false,or_self,ite_false,ite_true]
  split_ifs <;> simp_all <;> omega

theorem joined_agrees_lt {m : Nat} (p q : Fin m→Fin m) (w a b : Fin m)
    (hp : p a<p b) (hq : q a<q b) : joinedValue p q w a<joinedValue p q w b := by
  have ha:=(p a).isLt;have hb:=(p b).isLt
  unfold joinedValue
  split_ifs <;> simp_all <;> omega

theorem joined_obeys {m : Nat} (p q : Fin m→Fin m) (hi : Function.Injective p) (hj : Function.Injective q)
    (cs : List (RepConstraint m)) (hp : obey p cs) (hq : obey q cs) (w : Fin m) :
    obey (rankOrder (joinedValue p q w)) cs := by
  intro c hc
  have he:=hp c hc
  have hf:=hq c hc
  by_cases h:c.1=c.2.1
  · rw [h] at he ⊢;simpa using he
  · by_cases hw:c.2.2=true
    · have ha:p c.1<p c.2.1:=of_decide_eq_true (he.trans hw)
      have hb:q c.1<q c.2.1:=of_decide_eq_true (hf.trans hw)
      rw [hw]
      exact decide_eq_true ((rankOrder_lt _ _ _).mpr (joined_agrees_lt p q w _ _ ha hb))
    · have hw':c.2.2=false:=Bool.eq_false_iff.mpr hw
      have ha:¬p c.1<p c.2.1:=of_decide_eq_false (he.trans hw')
      have hb:¬q c.1<q c.2.1:=of_decide_eq_false (hf.trans hw')
      have hpa:p c.2.1<p c.1:=lt_of_le_of_ne (le_of_not_gt ha) (fun he=>h (hi he.symm))
      have hqa:q c.2.1<q c.1:=lt_of_le_of_ne (le_of_not_gt hb) (fun he=>h (hj he.symm))
      have hg:rankOrder (joinedValue p q w) c.2.1<rankOrder (joinedValue p q w) c.1:=(rankOrder_lt _ _ _).mpr (joined_agrees_lt p q w _ _ hpa hqa)
      rw [hw']
      exact decide_eq_false (not_lt_of_ge (le_of_lt hg))

theorem before_set_fixed {m r : Nat} (hr : 0<r) (hm : r≤m) (cs : List (RepConstraint m)) (w : Fin m)
    (hw : ∀ q : Fin m→Fin m, Function.Injective q → obey q cs → q w=repTarget hr hm)
    (p q : Fin m→Fin m) (hi : Function.Injective p) (hj : Function.Injective q) (hp : obey p cs) (hq : obey q cs) :
    beforeSet (fun j=>(p j).val) w = beforeSet (fun j=>(q j).val) w := by
  let P:=beforeSet (fun j=>(p j).val) w
  let Q:=beforeSet (fun j=>(q j).val) w
  have hP:P.card=r-1:=by rw [before_card p hi,hw p hi hp];rfl
  have hQ:Q.card=r-1:=by rw [before_card q hj,hw q hj hq];rfl
  let u:=rankOrder (joinedValue p q w)
  have hu:=hw u (rankOrder_inj _ (joined_inj p q hi w)) (joined_obeys p q hi hj cs hp hq w)
  have hset:beforeSet (joinedValue p q w) w=P∪Q:=by
    ext x
    simp [P,Q,beforeSet,joined_below]
  have hc:=congrArg Fin.val hu
  change (beforeSet (joinedValue p q w) w).card=r-1 at hc
  rw [hset] at hc
  have eP:P=P∪Q:=Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have eQ:Q=P∪Q:=Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  exact eP.trans eQ.symm
#print axioms before_set_fixed
end MatchingCount.FullPair
