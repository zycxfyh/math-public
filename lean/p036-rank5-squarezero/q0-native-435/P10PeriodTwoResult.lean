import P10PeriodTwoUpper
import P10PeriodTwoLower

/-! UNCOMPILED exact-seven terminal for a fixed original q=-1 table.
It makes no assertion for other q=-1 algebras. -/
noncomputable section
namespace P10PeriodTwo
open Q0Native P10SharpField
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

theorem exact7(hTwo:(2:K)≠0):IsLeast {r:ℕ|PlenaryAt (mNeg (K:=K)) weight r} 7:=by
  refine ⟨upper7 hTwo,?_⟩
  intro r hr
  by_contra h
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show r≤6 by omega)
  have hC:=P10SharpField.conditions (-1:K) hTwo (neg_ne_zero.mpr one_ne_zero)
  have hp:PlenaryAt (mNeg (K:=K)) weight (r+k):=by
    clear hk
    induction k with
    | zero=>simpa using hr
    | succ k ih=>exact plenary_succ mNeg weight hC.baric ih
  exact no_rank6 hTwo (Eq.mp (congrArg (fun t:ℕ=>PlenaryAt (mNeg (K:=K)) weight t) hk.symm) hp)

theorem quotient_period_two(hTwo:(2:K)≠0)(u:K)(y:W):
    (mNeg (K:=K) (1,u,y) (1,u,y)).2.1=-u:=by rw [square_chart hTwo]

theorem actual_period_two_rank7(hTwo:(2:K)≠0):
    Conditions (mNeg (K:=K)) weight E n0 S ∧
    (∃ p:V,weight p=1∧mNeg (K:=K) p p=p) ∧
    (∀u:K,∀y:W,(mNeg (K:=K) (1,u,y) (1,u,y)).2.1=-u) ∧
    TrainAt (mNeg (K:=K)) weight 4 ∧(∀r<4,¬TrainAt (mNeg (K:=K)) weight r) ∧
    IsLeast {r:ℕ|PlenaryAt (mNeg (K:=K)) weight r} 7:=by
  have hc:(-1:K)≠0:=neg_ne_zero.mpr one_ne_zero
  have hp:=P10SharpField.p_idempotent (-1:K)
  have hR:=P10SharpField.rank_exact (-1:K) hTwo hc
  exact ⟨P10SharpField.conditions (-1:K) hTwo hc,⟨p,hp.1,hp.2⟩,
    quotient_period_two hTwo,hR.1,hR.2,exact7 hTwo⟩

#print axioms exact7
#print axioms quotient_period_two
#print axioms actual_period_two_rank7
end P10PeriodTwo
