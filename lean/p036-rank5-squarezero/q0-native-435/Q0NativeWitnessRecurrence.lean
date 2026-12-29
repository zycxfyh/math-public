import Q0NativeWitness

/- Literal original coefficient recurrence, no polynomial library or
prior project object needed. Independent 4.35 candidate. -/
noncomputable section
namespace Q0NativeWitnessRecurrence
open Q0Native Q0NativeWitness
open scoped BigOperators

abbrev seq(x:V)(k:ℕ):V:=plenary m x k

/-- The literal principal rank-five model has a five-term independent
prefix of plenary powers. Every weight-one sequence is constant at p
after the fourth squaring, and E realizes that prefix. -/
theorem after_four(x:V)(hx:weight x=1):seq x 4=p:=by
  change x.1=1 at hx
  apply Prod.ext
  · simp [plenary,m,product,p,hx]
  · apply Prod.ext
    · rfl
    · funext i;fin_cases i <;> simp [plenary,m,product,p,hx] <;> ring

theorem after_five(x:V)(hx:weight x=1):seq x 5=seq x 4:=by
  change m (seq x 4) (seq x 4)=seq x 4
  rw [after_four x hx,p_idempotent.2]

/-- Exact native linear functional separating the fourth literal iterate
from the first four: ℓ=p-coordinate−n-coordinate−w-coordinate
−(b-coordinate)/2−(z-coordinate)/4. -/
def obs:V→ₗ[ℚ]ℚ where
  toFun x:=x.1-x.2.1-x.2.2 1-x.2.2 2/2-x.2.2 3/4
  map_add' x y:=by simp [Pi.add_apply] <;> ring
  map_smul' c x:=by simp [Pi.smul_apply,smul_eq_mul] <;> ring

theorem obs_zero:obs (seq E 0)=0:=by
  norm_num [obs,plenary,E,p,n0,Pi.add_apply]
theorem obs_one:obs (seq E 1)=0:=by
  norm_num [obs,plenary,m,product,E,p,n0,Pi.add_apply]
theorem obs_two:obs (seq E 2)=0:=by
  norm_num [obs,plenary,m,product,E,p,n0,Pi.add_apply]
theorem obs_three:obs (seq E 3)=0:=by
  norm_num [obs,plenary,m,product,E,p,n0,Pi.add_apply]
theorem obs_four:obs (seq E 4)=1:=by
  rw [after_four E weight_E]
  norm_num [obs,p]

theorem plenary_five:PlenaryAt m weight 5:=by
  refine ⟨fun i=>if i=4 then -1 else 0,?_⟩
  intro x hx
  have hs:=after_five x hx
  change plenary m x 5=plenary m x 4 at hs
  rw [hs]
  norm_num [Finset.sum_range_succ] <;> module

theorem no_plenary_four:¬PlenaryAt m weight 4:=by
  rintro ⟨c,hc⟩
  have hh:=congrArg obs (hc E weight_E)
  simp only [map_add,map_sum,map_smul,map_zero,Finset.sum_range_succ,
    Finset.sum_range_zero,obs_zero,obs_one,obs_two,obs_three,obs_four,smul_zero,
    add_zero] at hh
  exact one_ne_zero hh

theorem no_lower(r:ℕ)(hr:r<5):¬PlenaryAt m weight r:=by
  intro h
  have h4:r≤4:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h4
  have hpad:PlenaryAt m weight (r+k):=by
    clear hk
    induction k with
    | zero=>simpa using h
    | succ k ih=>exact Q0Native.plenary_succ m weight conditions.baric ih
  exact no_plenary_four (Eq.mp (congrArg (PlenaryAt m weight) hk.symm) hpad)

theorem exact_plenary_rank:IsLeast {r:ℕ|PlenaryAt m weight r} 5:=by
  refine ⟨plenary_five,?_⟩
  intro r hr
  by_contra h
  exact no_lower r (by omega) hr

/-- The actual explicit model independently consumes the general q0 upper,
so the upper and lower meet at the original literal rank five. -/
theorem witness_upper_from_general:PlenaryAt m weight 5:=
  q0_upper m weight E n0 S conditions zero_quotient ⟨p,p_idempotent.1,p_idempotent.2⟩

#print axioms after_four
#print axioms no_plenary_four
#print axioms exact_plenary_rank
#print axioms witness_upper_from_general
end Q0NativeWitnessRecurrence
