import MatchDenseBits
namespace MatchingCount.DenseAnnouncement

def sensitive {q:Nat} (i:Fin q) (c:Constraint (2*q)) : Prop :=
  ¬ ((bitOrder noBits c.1 < bitOrder noBits c.2) ↔
      (bitOrder (oneBit i.val) c.1 < bitOrder (oneBit i.val) c.2))

theorem unchanged_of_block_ne {q:Nat} (i:Fin q) (x:Key (2*q))
    (hne:blockOf x.val≠i.val) :
    bitOrder (oneBit i.val) x=bitOrder noBits x := by
  apply Fin.ext
  change rankNat q x.val (oneBit i.val)=rankNat q x.val noBits
  simp [rankNat,oneBit,noBits,hne]

theorem sensitive_support {q:Nat} (i:Fin q) (c:Constraint (2*q)) (h:sensitive i c) :
    blockOf c.1.val=i.val ∨ blockOf c.2.val=i.val := by
  by_contra hn
  push_neg at hn
  apply h
  rw [unchanged_of_block_ne i c.1 hn.1,unchanged_of_block_ne i c.2 hn.2]

theorem sensitive_unique {q:Nat} (i j:Fin q) (c:Constraint (2*q))
    (hi:sensitive i c) (hj:sensitive j c) : i=j := by
  by_contra hne
  have hij:i.val≠j.val:=fun H=>hne (Fin.ext H)
  have hji:j.val≠i.val:=Ne.symm hij
  have hsx:slotOf c.1.val<4:=by unfold slotOf;omega
  have hsy:slotOf c.2.val<4:=by unfold slotOf;omega
  have hix:blockOf c.1.val<q:=by unfold blockOf;have H:=c.1.isLt;omega
  have hiy:blockOf c.2.val<q:=by unfold blockOf;have H:=c.2.isLt;omega
  have HX:slotOf c.1.val=0 ∨ slotOf c.1.val=1 ∨ slotOf c.1.val=2 ∨ slotOf c.1.val=3:=by omega
  have HY:slotOf c.2.val=0 ∨ slotOf c.2.val=1 ∨ slotOf c.2.val=2 ∨ slotOf c.2.val=3:=by omega
  have H1:=sensitive_support i c hi
  have H2:=sensitive_support j c hj
  change ¬(rankNat q c.1.val noBits<rankNat q c.2.val noBits ↔
    rankNat q c.1.val (oneBit i.val)<rankNat q c.2.val (oneBit i.val)) at hi
  change ¬(rankNat q c.1.val noBits<rankNat q c.2.val noBits ↔
    rankNat q c.1.val (oneBit j.val)<rankNat q c.2.val (oneBit j.val)) at hj
  rcases H1 with hxi|hyi <;> rcases H2 with hxj|hyj
  · exact hij (hxi.symm.trans hxj)
  · rw [hxi] at hix
    rw [hyj] at hiy
    rcases HX with Hx|Hx|Hx|Hx <;> rcases HY with Hy|Hy|Hy|Hy <;>
      simp [rankNat,noBits,oneBit,hxi,hyj,hij,hji,Hx,Hy] at hi hj <;> omega
  · rw [hxj] at hix
    rw [hyi] at hiy
    rcases HX with Hx|Hx|Hx|Hx <;> rcases HY with Hy|Hy|Hy|Hy <;>
      simp [rankNat,noBits,oneBit,hxj,hyi,hij,hji,Hx,Hy] at hi hj <;> omega
  · exact hij (hyi.symm.trans hyj)

noncomputable def sensitiveCode {q:Nat} (c:Constraint (2*q)) : Option (Fin q) := by
  classical
  exact if h:∃ i,sensitive i c then some (Classical.choose h) else none

theorem sensitiveCode_eq {q:Nat} (c:Constraint (2*q)) (i:Fin q) (hi:sensitive i c) :
    sensitiveCode c=some i := by
  classical
  have h:∃ j,sensitive j c:=⟨i,hi⟩
  unfold sensitiveCode
  rw [dif_pos h,sensitive_unique (Classical.choose h) i c (Classical.choose_spec h) hi]

#print axioms sensitive_unique
#print axioms sensitiveCode_eq
end MatchingCount.DenseAnnouncement

