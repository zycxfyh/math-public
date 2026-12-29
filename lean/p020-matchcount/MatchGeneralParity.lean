import MatchGeneralOriginal
namespace MatchingCount.GeneralLower
open RankTwo RankTwo.AnnZero.ExactCandidate FullPair

theorem count_initial_pairs {m r : Nat} (hr:r<m) :
    (Finset.univ.filter fun j:Fin m=>j.val<r).card=r := by
  exact before_card (fun j : Fin m=>j) (fun _ _ h=>h) ⟨r,hr⟩

def suffix {m : Nat} (b:Key m) : Finset (Key m) :=
  Finset.univ.filter fun x=>b<x

theorem suffix_card {m : Nat} (b:Key m) (hb:b.val+1<2*m) :
    (suffix b).card=2*m-(b.val+1) := by
  let k:Key m:=⟨b.val+1,hb⟩
  have H : suffix b = Finset.univ \ beforeSet (fun x:Key m=>x.val) k := by
    ext x
    simp [suffix,beforeSet,k]
  rw [H,Finset.card_sdiff]
  simp only [Finset.inter_univ,Finset.card_univ,Fintype.card_fin]
  rw [before_card (fun x:Key m=>x) (fun _ _ h=>h)]

theorem promote_prefix_general {m : Nat} (p : Order m) (hi:Function.Injective p)
    (k x:Key m) (hx:k<p x) (y:Key m) :
    promote p x k.val (Nat.le_of_lt hx) y≤k ↔ p y<k ∨ y=x := by
  have hxv:k.val<(p x).val:=hx
  by_cases he:y=x
  · subst y
    simp [promote,promoteVal]
  · have hne:(p y).val≠(p x).val:=fun H=>he (hi (Fin.ext H))
    change promoteVal (p x).val k.val (p y).val≤k.val ↔ (p y).val<k.val ∨ y=x
    simp [promoteVal,hne,he]
    split <;> omega

def oddTarget {m r:Nat} (h:2*r+1<2*m) : Key m := ⟨2*r,by omega⟩

theorem odd_legal {m r : Nat} (h:2*r+1<2*m) :
    Legal (oddTarget h) (some r) (fun x=>x) := by
  refine ⟨fun _ _ H=>H,?_⟩
  change (Finset.univ.filter fun j:Fin m=>left j≤oddTarget h ∧ right j≤oddTarget h).card=r
  have H: (Finset.univ.filter fun j:Fin m=>left j≤oddTarget h ∧ right j≤oddTarget h)=
      Finset.univ.filter fun j:Fin m=>j.val<r := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (2*j.val≤2*r ∧ 2*j.val+1≤2*r) ↔ j.val<r
    omega
  rw [H,count_initial_pairs (by omega:r<m)]

theorem odd_promoted_legal {m r : Nat} (h:2*r+1<2*m)
    (x:Key m) (hx:oddTarget h<x) :
    Legal (oddTarget h) (some r) (promote (fun y=>y) x (oddTarget h).val (Nat.le_of_lt hx)) := by
  refine ⟨promote_inj (fun y=>y) (fun _ _ H=>H) x _ _,?_⟩
  change (Finset.univ.filter fun j:Fin m=>_).card=r
  simp only [promote_prefix_general (fun y:Key m=>y) (fun _ _ H=>H) (oddTarget h) x hx]
  have H : (Finset.univ.filter fun j:Fin m=>
      (left j<oddTarget h ∨ left j=x) ∧ (right j<oddTarget h ∨ right j=x))=
      Finset.univ.filter fun j:Fin m=>j.val<r := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hxv:2*r<x.val:=hx
    change ((2*j.val<2*r ∨ left j=x) ∧ (2*j.val+1<2*r ∨ right j=x)) ↔ j.val<r
    constructor
    · rintro ⟨ha,hb⟩
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · omega
      · have hv:=congrArg Fin.val hb
        change 2*j.val+1=x.val at hv
        omega
      · have hv:=congrArg Fin.val ha
        change 2*j.val=x.val at hv
        omega
      · have hv:=congrArg Fin.val (ha.trans hb.symm)
        change 2*j.val=2*j.val+1 at hv
        omega
    · intro hj
      exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
  rw [H,count_initial_pairs (by omega:r<m)]

theorem odd_worst_lower {m r:Nat} (h:2*r+1<2*m) (t:Tree m)
    (hc:Correct (oddTarget h) (some r) [] t) :
    ∃ p, Legal (oddTarget h) (some r) p ∧ 2*m-1≤actualCost p t := by
  refine ⟨fun x=>x,odd_legal h,?_⟩
  have H:=charge_original_bound (fun x:Key m=>x) (oddTarget h) (some r)
    (odd_legal h) t hc (suffix (oddTarget h))
    (fun x hx=>(Finset.mem_filter.mp hx).2)
    (fun x hx=>odd_promoted_legal h x (Finset.mem_filter.mp hx).2)
  rw [suffix_card _ h] at H
  change 2*r+(2*m-(2*r+1))≤actualCost (fun x=>x) t at H
  omega

def swapNat (r v:Nat) : Nat :=
  if v=2*r+1 then 2*r+2 else if v=2*r+2 then 2*r+1 else v

def evenOrder {m r:Nat} (h:2*r+2<2*m) (x:Key m) : Key m :=
  ⟨swapNat r x.val,by have hx:=x.isLt; unfold swapNat; split_ifs <;> omega⟩

theorem even_inj {m r:Nat} (h:2*r+2<2*m) : Function.Injective (evenOrder h) := by
  intro a b he
  have H:=congrArg Fin.val he
  change swapNat r a.val=swapNat r b.val at H
  apply Fin.ext
  unfold swapNat at H
  split_ifs at H <;> omega

def evenTarget {m r:Nat} (h:2*r+2<2*m) : Key m := ⟨2*r+1,by omega⟩
def evenSuffix {m r:Nat} (h:2*r+2<2*m) : Key m := ⟨2*r+2,h⟩

theorem even_lt_left {m r:Nat} (h:2*r+2<2*m) (j:Fin m) :
    evenOrder h (left j)<evenTarget h ↔ j.val≤r := by
  change swapNat r (2*j.val)<2*r+1 ↔ j.val≤r
  unfold swapNat
  split <;> try omega
  split <;> omega

theorem even_lt_right {m r:Nat} (h:2*r+2<2*m) (j:Fin m) :
    evenOrder h (right j)<evenTarget h ↔ j.val<r := by
  change swapNat r (2*j.val+1)<2*r+1 ↔ j.val<r
  unfold swapNat
  split <;> try omega
  split <;> omega

theorem even_legal {m r:Nat} (h:2*r+2<2*m) :
    Legal (evenTarget h) (some r) (evenOrder h) := by
  refine ⟨even_inj h,?_⟩
  change (Finset.univ.filter fun j:Fin m=>evenOrder h (left j)≤evenTarget h ∧
    evenOrder h (right j)≤evenTarget h).card=r
  have H : (Finset.univ.filter fun j:Fin m=>evenOrder h (left j)≤evenTarget h ∧
    evenOrder h (right j)≤evenTarget h)=Finset.univ.filter fun j:Fin m=>j.val<r := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (swapNat r (2*j.val)≤2*r+1 ∧ swapNat r (2*j.val+1)≤2*r+1) ↔ j.val<r
    unfold swapNat
    split_ifs <;> omega
  rw [H,count_initial_pairs (by omega:r<m)]

theorem even_outside {m r:Nat} (h:2*r+2<2*m) (x:Key m) (hx:evenSuffix h<x) :
    evenTarget h<evenOrder h x := by
  change 2*r+2<x.val at hx
  change 2*r+1<swapNat r x.val
  unfold swapNat
  split_ifs <;> omega

theorem even_promoted_legal {m r:Nat} (h:2*r+2<2*m) (x:Key m) (hx:evenSuffix h<x) :
    Legal (evenTarget h) (some r) (promote (evenOrder h) x (evenTarget h).val (Nat.le_of_lt (even_outside h x hx))) := by
  refine ⟨promote_inj (evenOrder h) (even_inj h) x _ _,?_⟩
  change (Finset.univ.filter fun j:Fin m=>_).card=r
  simp only [promote_prefix_general (evenOrder h) (even_inj h) (evenTarget h) x (even_outside h x hx)]
  simp only [even_lt_left,even_lt_right]
  have H : (Finset.univ.filter fun j:Fin m=>
      (j.val≤r ∨ left j=x) ∧ (j.val<r ∨ right j=x))=
      Finset.univ.filter fun j:Fin m=>j.val<r := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hxv:2*r+2<x.val:=hx
    constructor
    · rintro ⟨ha,hb⟩
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · omega
      · have hv:=congrArg Fin.val hb
        change 2*j.val+1=x.val at hv
        omega
      · omega
      · have hv:=congrArg Fin.val (ha.trans hb.symm)
        change 2*j.val=2*j.val+1 at hv
        omega
    · intro hj
      exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
  rw [H,count_initial_pairs (by omega:r<m)]

theorem even_worst_lower {m r:Nat} (h:2*r+2<2*m) (t:Tree m)
    (hc:Correct (evenTarget h) (some r) [] t) :
    ∃ p, Legal (evenTarget h) (some r) p ∧ 2*m-2≤actualCost p t := by
  refine ⟨evenOrder h,even_legal h,?_⟩
  have H:=charge_original_bound (evenOrder h) (evenTarget h) (some r)
    (even_legal h) t hc (suffix (evenSuffix h))
    (fun x hx=>even_outside h x (Finset.mem_filter.mp hx).2)
    (fun x hx=>even_promoted_legal h x (Finset.mem_filter.mp hx).2)
  have hb:2*r+3<2*m:=by omega
  rw [suffix_card _ hb] at H
  change 2*r+1+(2*m-(2*r+3))≤actualCost (evenOrder h) t at H
  omega
#print axioms odd_worst_lower
#print axioms even_worst_lower
end MatchingCount.GeneralLower

