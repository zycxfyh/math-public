import MatchGeneralParity
import MatchSharpLeaf
namespace MatchingCount.GeneralLower
open RankTwo FullPair SharpLeaf

def countFromSet {m:Nat} (B:Finset (Key m)) : Nat :=
  (Finset.univ.filter fun j:Fin m=>left j∈B ∧ right j∈B).card

theorem rankPrefix_pairCount {m:Nat} (p:Order m) (k:Key m) :
    countFromSet (rankPrefix (fun x=>(p x).val) (k.val+1))=pairCount p k := by
  simp [countFromSet,rankPrefix,pairCount,Nat.lt_succ_iff]

theorem rankPrefix_card_for_order {m:Nat} (p:Order m) (hp:Function.Injective p) (x:Key m) :
    (rankPrefix (fun y=>(p y).val) (p x).val).card=(p x).val :=
  before_card p hp x

theorem even_star_certificate {m r:Nat} (h:2*r+2<2*m) :
    ∃ w:Key m, ∃ cs:State m, cs.length+2=2*m ∧
      (∃ p:Order m, Legal (evenTarget h) (some r) p ∧ Respects p cs) ∧
      ∀ p:Order m, Legal (evenTarget h) (some r) p → Respects p cs → p w=evenTarget h := by
  let i:Fin m:=⟨r,by omega⟩
  let j:Fin m:=⟨r+1,by omega⟩
  let w:=left j
  let u:=right i
  let q:=evenOrder h
  let k:=evenTarget h
  let B:=rankPrefix (fun x=>(q x).val) (k.val+1)
  have hwv:w.val=2*r+2:=rfl
  have huv:u.val=2*r+1:=rfl
  have hqw:q w=k:=by
    apply Fin.ext
    change swapNat r (2*r+2)=2*r+1
    simp [swapNat]
  have hqu:(q u).val=2*r+2:=by
    change swapNat r (2*r+1)=2*r+2
    simp [swapNat]
  have hw:w∈B:=by simp [B,rankPrefix,hqw]
  have hu:u∉B:=by simp [B,rankPrefix,hqu,k,evenTarget]
  have hcB:B.card=k.val+1:=by
    have H:=rankPrefix_card_for_order q (even_inj h) u
    rw [hqu] at H
    change (rankPrefix (fun y=>(q y).val) (2*r+2)).card=2*r+2 at H
    exact H
  have hbad : ¬ countFromSet (insert u (B.erase w))=r := by
    have HB : ∀ x:Key m, x∈insert u (B.erase w) ↔ x.val≤2*r+1 := by
      intro x
      simp only [Finset.mem_insert,Finset.mem_erase,B,rankPrefix,Finset.mem_filter,Finset.mem_univ,true_and]
      have huw:u≠w:=by intro He;have H:=congrArg Fin.val He;omega
      by_cases hxu:x=u
      · subst x
        simp [huv]
      · by_cases hxw:x=w
        · subst x
          simp [Ne.symm huw,hwv]
        · have ha:x.val≠2*r+1:=fun H=>hxu (Fin.ext (H.trans huv.symm))
          have hb:x.val≠2*r+2:=fun H=>hxw (Fin.ext (H.trans hwv.symm))
          simp only [hxu,hxw,false_or,not_false_eq_true,true_and]
          change (x≠w ∧ swapNat r x.val < 2*r+2) ↔ x.val≤2*r+1
          simp [hxw,swapNat,ha,hb] <;> omega
    have H : (Finset.univ.filter fun a:Fin m=>left a∈insert u (B.erase w) ∧ right a∈insert u (B.erase w))=
      Finset.univ.filter fun a:Fin m=>a.val<r+1 := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,HB]
      change (2*a.val≤2*r+1 ∧ 2*a.val+1≤2*r+1) ↔ a.val<r+1
      omega
    unfold countFromSet
    rw [H,count_initial_pairs (by omega:r+1<m)]
    omega
  refine ⟨w,starWord B w u,?_ ,⟨q,even_legal h,?_⟩,?_⟩
  · simpa using starWord_length B w u hw hu
  · intro c hc
    simp only [starWord,List.mem_append,List.mem_map,Finset.mem_toList] at hc
    rcases hc with ⟨a,ha,he⟩|⟨a,ha,he⟩
    · subst c
      have hm: a∈B:=(Finset.mem_erase.mp ha).2
      have hne:a≠w:=(Finset.mem_erase.mp ha).1
      have hle:(q a).val<k.val+1:=(Finset.mem_filter.mp hm).2
      change q a<q w
      rw [hqw]
      have hn:q a≠k:=fun He=>hne ((even_inj h) (He.trans hqw.symm))
      exact lt_of_le_of_ne (show q a≤k from Nat.le_of_lt_succ hle) hn
    · subst c
      have hnot:a∉B:=fun H=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_insert.mpr (Or.inr H))
      have hgt: ¬(q a).val<k.val+1:=fun H=>hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
      change q w<q a
      rw [hqw]
      exact Nat.lt_of_not_ge (fun H=>hgt (Nat.lt_succ_of_le H))
  · intro p hp hrs
    apply Fin.ext
    have hP : countFromSet (rankPrefix (fun x=>(p x).val) (k.val+1))=r:=by
      rw [rankPrefix_pairCount]
      exact hp.2
    have H:=star_output (fun x=>(p x).val) (k.val+1) B w u hw hu hcB
      (fun a b He=>hp.1 (Fin.ext He)) (rankPrefix_card_for_order p hp.1)
      (fun S=>countFromSet S=r) hP hbad
      (by
        intro a ha hne
        have hm:(a,w)∈starWord B w u:=by
          simp only [starWord,List.mem_append,List.mem_map,Finset.mem_toList]
          exact Or.inl ⟨a,Finset.mem_erase.mpr ⟨hne,ha⟩,rfl⟩
        exact hrs _ hm)
      (by
        intro a ha hne
        have hm:(w,a)∈starWord B w u:=by
          simp only [starWord,List.mem_append,List.mem_map,Finset.mem_toList]
          exact Or.inr ⟨a,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [hne,ha]⟩,rfl⟩
        exact hrs _ hm)
    omega

theorem worst_announcement_nonfull {m:Nat} (k:Key m) (hk:k.val+1<2*m) :
    ∃ r:Nat, (∃ p:Order m, Legal k (some r) p) ∧
      ∀ t:Tree m, Correct k (some r) [] t →
        ∃ p, Legal k (some r) p ∧
          (if k.val%2=0 then 2*m-1 else 2*m-2)≤actualCost p t := by
  let r:=k.val/2
  by_cases he:k.val%2=0
  · have hh:2*r+1<2*m:=by dsimp [r];omega
    have hk':oddTarget hh=k:=Fin.ext (by dsimp [oddTarget,r];omega)
    refine ⟨r,⟨fun x=>x,?_⟩,?_⟩
    · rw [←hk']; exact odd_legal hh
    · intro t hc
      simpa [hk',he] using odd_worst_lower hh t (hk'.symm ▸ hc)
  · have hh:2*r+2<2*m:=by dsimp [r];omega
    have hk':evenTarget hh=k:=Fin.ext (by dsimp [evenTarget,r];omega)
    refine ⟨r,⟨evenOrder hh,?_⟩,?_⟩
    · rw [←hk']; exact even_legal hh
    · intro t hc
      simpa [hk',he] using even_worst_lower hh t (hk'.symm ▸ hc)
#print axioms even_star_certificate
#print axioms worst_announcement_nonfull
end MatchingCount.GeneralLower

