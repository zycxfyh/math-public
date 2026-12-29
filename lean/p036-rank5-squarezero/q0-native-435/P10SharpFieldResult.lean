import P10SharpFieldOrbit2
import P10SharpFieldOrbit3
import P10NativeGuardOriginal

/-! UNCOMPILED attainment over every field of characteristic different
from 2 and 3, using the identical integral J/A table with c=1 or 1/2.
The already verified rational exact10 witness remains unchanged. -/
noncomputable section
namespace P10SharpField
open Q0Native
variable {K:Type*}[Field K]
local notation "V"=>VSpace K

theorem exact_of_no9(c:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hc:c≠0)
    (hlower:¬PlenaryAt (m c) weight 9):
    IsLeast {r:ℕ|PlenaryAt (m c) weight r} 10:=by
  have hC:=conditions c hTwo hc
  refine ⟨P10NativeGuardOriginal.original_plenary_rank_at_most_ten
    (m c) weight E n0 S hC hTwo hThree ⟨p,(p_idempotent c).1,(p_idempotent c).2⟩,?_⟩
  intro r hr
  by_contra h
  have h9:r≤9:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h9
  apply hlower
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using hr
  | succ k ih=>exact plenary_succ (m c) weight hC.baric ih

theorem exact_rank10_3(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(h13:(13:K)≠0):
    IsLeast {r:ℕ|PlenaryAt (m (1:K)) weight r} 10:=
  exact_of_no9 1 hTwo hThree one_ne_zero (no_rank9_3 hTwo hThree h13)
theorem exact_rank10_2(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(h13:(13:K)=0):
    IsLeast {r:ℕ|PlenaryAt (m (1/2:K)) weight r} 10:=
  exact_of_no9 (1/2) hTwo hThree (div_ne_zero one_ne_zero hTwo) (no_rank9_2 hTwo hThree h13)

/-- Every allowed base field itself admits the literal sharp witness;
no passing to an algebraic closure or assuming infinitely many points. -/
theorem every_field_sharp10(hTwo:(2:K)≠0)(hThree:(3:K)≠0):
    ∃ c:K, Conditions (m c) weight E n0 S ∧
      (∃ p:V,weight p=1∧m c p p=p) ∧
      TrainAt (m c) weight 4 ∧ (∀r<4,¬TrainAt (m c) weight r) ∧
      IsLeast {r:ℕ|PlenaryAt (m c) weight r} 10:=by
  by_cases h13:(13:K)=0
  · let c:K:=1/2
    have hc:c≠0:=div_ne_zero one_ne_zero hTwo
    exact ⟨c,conditions c hTwo hc,⟨p,(p_idempotent c).1,(p_idempotent c).2⟩,
      (rank_exact c hTwo hc).1,(rank_exact c hTwo hc).2,exact_rank10_2 hTwo hThree h13⟩
  · exact ⟨1,conditions 1 hTwo one_ne_zero,⟨p,(p_idempotent (1:K)).1,(p_idempotent (1:K)).2⟩,
      (rank_exact (1:K) hTwo one_ne_zero).1,(rank_exact (1:K) hTwo one_ne_zero).2,
      exact_rank10_3 hTwo hThree h13⟩
#print axioms exact_rank10_2
#print axioms exact_rank10_3
#print axioms every_field_sharp10
end P10SharpField
