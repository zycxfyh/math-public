import IndependentLinear
namespace MatchingCount.DenseAnnouncement

def blockOf (v:Nat) : Nat := v/4
def slotOf (v:Nat) : Nat := v%4

def rankNat (q v:Nat) (f:Nat→Bool) : Nat :=
  let i:=blockOf v
  let s:=slotOf v
  if s=0 then 2*i
  else if s=3 then 4*q-1-2*i
  else if (s=1 ∧ f i=true) ∨ (s=2 ∧ f i=false) then 2*i+1
  else 4*q-2-2*i

theorem rankNat_bound {q v:Nat} (hv:v<4*q) (f:Nat→Bool) :
    rankNat q v f<4*q := by
  have hi:blockOf v<q:=by unfold blockOf;omega
  simp only [rankNat]
  split_ifs <;> omega

def bitOrder {q:Nat} (f:Nat→Bool) (x:Key (2*q)) : Key (2*q) :=
  ⟨rankNat q x.val f,by have hx:=x.isLt;have H:=rankNat_bound (by omega :x.val<4*q) f;omega⟩

theorem bitOrder_inj {q:Nat} (f:Nat→Bool) : Function.Injective (@bitOrder q f) := by
  intro x y he
  have hx:x.val<4*q:=by have H:=x.isLt;omega
  have hy:y.val<4*q:=by have H:=y.isLt;omega
  have hix:blockOf x.val<q:=by unfold blockOf;omega
  have hiy:blockOf y.val<q:=by unfold blockOf;omega
  have hsx:slotOf x.val<4:=by unfold slotOf;omega
  have hsy:slotOf y.val<4:=by unfold slotOf;omega
  have H:=congrArg Fin.val he
  change rankNat q x.val f=rankNat q y.val f at H
  apply Fin.ext
  have heq : blockOf x.val=blockOf y.val ∧ slotOf x.val=slotOf y.val := by
    simp only [rankNat] at H
    split_ifs at H with hx0 hx3 hxl hy0 hy3 hyl <;> try omega
    all_goals
      have hi:blockOf x.val=blockOf y.val:=by omega
      refine ⟨hi,?_⟩
      have hF:=congrArg f hi
      cases hb:f (blockOf y.val) <;> simp_all <;> omega
  unfold blockOf slotOf at heq
  omega

def denseTarget {q:Nat} (hq:0<q) : Key (2*q) := ⟨2*q-1,by omega⟩
def noBits : Nat→Bool := fun _=>false
def oneBit (i:Nat) : Nat→Bool := fun j=>decide (j=i)

theorem pair_full_iff {q:Nat} (hq:0<q) (f:Nat→Bool) (j:Fin (2*q)) :
    (bitOrder f (left j)≤denseTarget hq ∧ bitOrder f (right j)≤denseTarget hq) ↔
      j.val%2=0 ∧ f (j.val/2)=true := by
  have hj:=j.isLt
  have hi:j.val/2<q:=by omega
  change (rankNat q (2*j.val) f≤2*q-1 ∧ rankNat q (2*j.val+1) f≤2*q-1) ↔ _
  have hblock1:blockOf (2*j.val)=j.val/2:=by unfold blockOf;omega
  have hblock2:blockOf (2*j.val+1)=j.val/2:=by unfold blockOf;omega
  have hslot1:slotOf (2*j.val)=2*(j.val%2):=by unfold slotOf;omega
  have hslot2:slotOf (2*j.val+1)=2*(j.val%2)+1:=by unfold slotOf;omega
  unfold rankNat
  simp only [hblock1,hblock2,hslot1,hslot2]
  have H:j.val%2=0 ∨ j.val%2=1:=by omega
  rcases H with H|H <;> cases h:f (j.val/2) <;> simp [H,h] <;> omega

theorem noBits_count {q:Nat} (hq:0<q) :
    pairCount (bitOrder (q:=q) noBits) (denseTarget hq)=0 := by
  unfold pairCount
  simp only [pair_full_iff hq]
  simp [noBits]

theorem oneBit_count {q:Nat} (hq:0<q) (i:Fin q) :
    pairCount (bitOrder (q:=q) (oneBit i.val)) (denseTarget hq)=1 := by
  unfold pairCount
  simp only [pair_full_iff hq]
  let j:Fin (2*q):=⟨2*i.val,by have H:=i.isLt;omega⟩
  have H:(Finset.univ.filter fun k:Fin (2*q)=>k.val%2=0 ∧ oneBit i.val (k.val/2)=true)={j}:=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,oneBit,decide_eq_true_eq,Finset.mem_singleton]
    constructor
    · rintro ⟨he,hh⟩
      apply Fin.ext
      change x.val=2*i.val
      omega
    · intro he
      subst x
      change (2*i.val)%2=0 ∧ (2*i.val)/2=i.val
      omega
  rw [H,Finset.card_singleton]

#print axioms bitOrder_inj
#print axioms noBits_count
#print axioms oneBit_count
end MatchingCount.DenseAnnouncement

