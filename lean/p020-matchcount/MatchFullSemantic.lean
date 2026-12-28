import MatchFullBlock
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero

def fullPairs {m r : Nat} (hr : 0<r) (hm : r≤m) (p : Order m) : Finset (Fin m) :=
  Finset.univ.filter fun j=>p (left j)≤fullTarget hr hm ∧ p (right j)≤fullTarget hr hm

def topKeys {m r : Nat} (hr : 0<r) (hm : r≤m) (p : Order m) : Finset (Key m) :=
  Finset.univ.filter fun x=>p x≤fullTarget hr hm

def leftEmb (m : Nat) : Fin m ↪ Key m :=
  ⟨left,fun a b h=>by simpa only [pairOf_left] using congrArg pairOf h⟩
def rightEmb (m : Nat) : Fin m ↪ Key m :=
  ⟨right,fun a b h=>by simpa only [pairOf_right] using congrArg pairOf h⟩

theorem top_card {m r : Nat} (hr : 0<r) (hm : r≤m) (p : Order m) (hi : Function.Injective p) :
    (topKeys hr hm p).card=2*r := by
  let e : Key m ≃ Key m := Equiv.ofBijective p ⟨hi,Finite.surjective_of_injective hi⟩
  let emb : Fin (2*r) ↪ Key m := ⟨fun j=>⟨j.val,by omega⟩,fun a b h=>Fin.ext (congrArg (fun x : Key m => x.val) h)⟩
  have he : (topKeys hr hm p).map e.toEmbedding = (Finset.univ : Finset (Fin (2*r))).map emb := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hjx⟩:=Finset.mem_map.mp hx
      have ht:= (Finset.mem_filter.mp hj).2
      change (p j).val≤2*r-1 at ht
      refine Finset.mem_map.mpr ⟨⟨(p j).val,by omega⟩,Finset.mem_univ _,?_⟩
      exact hjx
    · intro hx
      obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hx
      have ht:x.val<2*r:=by rw [←hj]; exact j.isLt
      refine Finset.mem_map.mpr ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply x⟩
      change (e (e.symm x)).val≤2*r-1
      rw [e.apply_symm_apply]
      omega
  have hc:=congrArg Finset.card he
  simpa using hc

theorem full_cover {m r : Nat} (hr : 0<r) (hm : r≤m) (p : Order m)
    (hp : Legal (fullTarget hr hm) (some r) p) :
    (fullPairs hr hm p).map (leftEmb m) ∪ (fullPairs hr hm p).map (rightEmb m)=topKeys hr hm p := by
  have hc:(fullPairs hr hm p).card=r:=hp.2
  have hd:Disjoint ((fullPairs hr hm p).map (leftEmb m)) ((fullPairs hr hm p).map (rightEmb m)) := by
    apply Finset.disjoint_left.mpr
    intro x hl hR
    obtain ⟨a,_,ha⟩:=Finset.mem_map.mp hl
    obtain ⟨b,_,hb⟩:=Finset.mem_map.mp hR
    have hh:=congrArg Fin.val (ha.trans hb.symm)
    change 2*a.val=2*b.val+1 at hh
    omega
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_union.mp hx with hl|hR
    · obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hl
      change left a=x at he
      subst x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
    · obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hR
      change right a=x at he
      subst x
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.2⟩
  · rw [Finset.card_union_of_disjoint hd]
    simp [hc,top_card hr hm p hp.1]
    omega

theorem top_pair_iff {m r : Nat} (hr : 0<r) (hm : r≤m) (p : Order m)
    (hp : Legal (fullTarget hr hm) (some r) p) (x : Key m) :
    p x≤fullTarget hr hm ↔ pairOf x∈fullPairs hr hm p := by
  constructor
  · intro hx
    have hx':x∈topKeys hr hm p:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    rw [←full_cover hr hm p hp] at hx'
    rcases Finset.mem_union.mp hx' with hl|hR
    · obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hl
      change left a=x at he
      rw [←he,pairOf_left]
      exact ha
    · obtain ⟨a,ha,he⟩:=Finset.mem_map.mp hR
      change right a=x at he
      rw [←he,pairOf_right]
      exact ha
  · intro hx
    have hh: p (left (pairOf x))≤fullTarget hr hm ∧ p (right (pairOf x))≤fullTarget hr hm:=(Finset.mem_filter.mp hx).2
    rcases pair_same x with h|h
    · exact h ▸ hh.1
    · exact h ▸ hh.2

#print axioms full_cover
#print axioms top_pair_iff
end MatchingCount.FullPair
