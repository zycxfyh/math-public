import IndependentExactOrderedAudit
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero
def fullTarget {m r : Nat} (hr : 0<r) (hm : r≤m) : Key m := ⟨2*r-1,by omega⟩
def repTarget {m r : Nat} (hr : 0<r) (hm : r≤m) : Fin m := ⟨r-1,by omega⟩
def repCost {m : Nat} (q : Fin m → Fin m) : SmallTree m → Nat
  | .leaf _ => 0
  | .ask a b y n => (if q a<q b then repCost q y else repCost q n)+1
def repEval {m : Nat} (q : Fin m → Fin m) : SmallTree m → Fin m
  | .leaf x => x
  | .ask a b y n => if q a<q b then repEval q y else repEval q n

def RepCorrect {m r : Nat} (hr : 0<r) (hm : r≤m) (t : SmallTree m) : Prop :=
  ∀ q : Fin m → Fin m, Function.Injective q → q (repEval q t)=repTarget hr hm

def side {m : Nat} (flip : Fin m → Bool) (x : Key m) : Nat :=
  if flip (pairOf x) then 1-x.val%2 else x.val%2

def blockOrder {m : Nat} (q : Fin m → Fin m) (flip : Fin m → Bool) (x : Key m) : Key m :=
  ⟨2*(q (pairOf x)).val+side flip x,by
    have h:side flip x≤1:=by unfold side;split <;> omega
    have hh:=(q (pairOf x)).isLt
    omega⟩

theorem side_le {m : Nat} (flip : Fin m → Bool) (x : Key m) : side flip x≤1 := by
  unfold side;split <;> omega

theorem block_inj {m : Nat} (q : Fin m → Fin m) (hq : Function.Injective q) (f : Fin m → Bool) :
    Function.Injective (blockOrder q f) := by
  intro a b he
  have hv:=congrArg Fin.val he
  change 2*(q (pairOf a)).val+side f a=2*(q (pairOf b)).val+side f b at hv
  have ha:=side_le f a; have hb:=side_le f b
  have hp : pairOf a=pairOf b := hq (Fin.ext (by omega))
  have hs:side f a=side f b:=by rw [hp] at hv;omega
  unfold side at hs
  rw [hp] at hs
  have hmod : a.val%2=b.val%2 := by split at hs <;> omega
  have hdiv:=congrArg Fin.val hp
  change a.val/2=b.val/2 at hdiv
  exact Fin.ext (by omega)

theorem block_cross {m : Nat} (q : Fin m → Fin m) (hq : Function.Injective q) (f : Fin m → Bool)
    (a b : Key m) (h : pairOf a≠pairOf b) :
    blockOrder q f a < blockOrder q f b ↔ q (pairOf a)<q (pairOf b) := by
  have ht : (q (pairOf a)).val ≠ (q (pairOf b)).val := fun he=>h (hq (Fin.ext he))
  have ha:=side_le f a;have hb:=side_le f b
  change 2*(q (pairOf a)).val+side f a < 2*(q (pairOf b)).val+side f b ↔ (q (pairOf a)).val<(q (pairOf b)).val
  omega

theorem block_same_false {m : Nat} (q : Fin m → Fin m) (a b : Key m) (h : pairOf a=pairOf b) :
    blockOrder q (fun _=>false) a < blockOrder q (fun _=>false) b ↔ a<b := by
  have hd:=congrArg Fin.val h
  change a.val/2=b.val/2 at hd
  change 2*(q (pairOf a)).val+side (fun _=>false) a < 2*(q (pairOf b)).val+side (fun _=>false) b ↔ a.val<b.val
  rw [h]
  simp [side]
  omega

theorem block_top {m r : Nat} (hr : 0<r) (hm : r≤m) (q : Fin m → Fin m) (f : Fin m → Bool) (x : Key m) :
    blockOrder q f x≤fullTarget hr hm ↔ (q (pairOf x)).val<r := by
  have hs:=side_le f x
  change 2*(q (pairOf x)).val+side f x≤2*r-1 ↔ (q (pairOf x)).val<r
  omega

-- A complete pair-order promise is realized by every permutation of the
-- m blocks and every independent orientation inside each block.
theorem block_legal {m r : Nat} (hr : 0<r) (hm : r≤m) (q : Fin m → Fin m)
    (hq : Function.Injective q) (f : Fin m → Bool) :
    Legal (fullTarget hr hm) (some r) (blockOrder q f) := by
  refine ⟨block_inj q hq f,?_⟩
  change (Finset.univ.filter fun j : Fin m => blockOrder q f (left j)≤fullTarget hr hm ∧ blockOrder q f (right j)≤fullTarget hr hm).card=r
  simp only [block_top,pairOf_left,pairOf_right,and_self]
  let e : Fin m ≃ Fin m := Equiv.ofBijective q ⟨hq,Finite.surjective_of_injective hq⟩
  let emb : Fin r ↪ Fin m := ⟨fun j=>⟨j.val,by omega⟩,fun a b h=>Fin.ext (congrArg (fun x : Fin m => x.val) h)⟩
  have he : (Finset.univ.filter fun j : Fin m => (q j).val<r).map e.toEmbedding = (Finset.univ : Finset (Fin r)).map emb := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,hjx⟩:=Finset.mem_map.mp hx
      have ht: (q j).val<r := (Finset.mem_filter.mp hj).2
      refine Finset.mem_map.mpr ⟨⟨(q j).val,ht⟩,Finset.mem_univ _,?_⟩
      exact hjx
    · intro hx
      obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hx
      have ht:x.val<r := by rw [←hj]; exact j.isLt
      refine Finset.mem_map.mpr ⟨e.symm x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply x⟩
      change (e (e.symm x)).val<r
      simpa using ht
  have hc:=congrArg Finset.card he
  simpa using hc
#print axioms block_legal
end MatchingCount.FullPair
