import P10SharpWitnessRank
import P10NativeGuardOriginal

/-! UNCOMPILED exact lower witness. A fixed ten-state table is checked
step-by-step under actual multiplication. Its displayed integer
observation vanishes on the first nine states and not the tenth.
The upper bound is the already verified literal original P10 theorem. -/
noncomputable section
namespace P10SharpWitness
open Q0Native
open scoped BigOperators

def state(i:Fin 10):V:=![
  (1,1,![0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,3,![0,0,0,0,0,0,0,0,0,0,2,1]),
  (1,9,![0,0,0,0,0,0,12,6,4,2,12,12]),
  (1,27,![0,216,36,-48,12,-68,252,234,36,30,54,117]),
  (1,81,![720,384,-12144,-1584,-13368,-2088,3672,7020,216,324,216,1080]),
  (1,243,![58752,-702000,-1281960,-32400,-1324080,-40608,46008,196020,1080,3132,810,9801]),
  (1,729,![3005424,-56199744,-78777360,-530064,-80033832,-640440,531684,5351346,4860,28998,2916,88452]),
  (1,2187,![124789248,-3033113688,-3833762724,-7612704,-3869108532,-8949204,5846580,145017054,20412,263898,10206,796797]),
  (1,6561,![4618920672,-136757693952,-163578292128,-100427040,-164548585296,-115601904,62180784,3920241240,81648,2385288,34992,7173360]),
  (1,19683,![159340131072,-5550886005984,-6415984299024,-1248304608,-6442354445184,-1413420192,645707376,105889553640,314928,21502584,118098,64566801])] i
theorem state0:state 0=E:=by
  apply Prod.ext
  · norm_num [state,E,p,n0]
  · apply Prod.ext
    · norm_num [state,E,p,n0]
    · funext i;fin_cases i <;> norm_num [state,E,p,n0,Pi.add_apply]
theorem stateStep(i:Fin 9):
    m (state i.castSucc) (state i.castSucc)=state i.succ:=by
  fin_cases i
  all_goals
    apply Prod.ext
    · norm_num [state,m,product,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · apply Prod.ext
      · norm_num [state,m,product,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      · funext j;fin_cases j <;> norm_num [state,m,product,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem stateIter(j:ℕ)(hj:j<10):plenary m E j=state ⟨j,hj⟩:=by
  induction j with
  | zero=>exact state0.symm
  | succ j ih=>
    have hj':j<10:=by omega
    rw [plenary,ih hj']
    exact stateStep ⟨j,by omega⟩

def obs:V→ₗ[ℚ]ℚ where
  toFun x:=(-3188646:ℚ)*x.1+(3188646:ℚ)*x.2.1+(1254557928:ℚ)*x.2.2 0+(-313689987:ℚ)*x.2.2 1+(3032865562:ℚ)*x.2.2 2+(268649771:ℚ)*x.2.2 3+(-2719178617:ℚ)*x.2.2 4+(-57656547:ℚ)*x.2.2 5+(1062882:ℚ)*x.2.2 6+(-3188646:ℚ)*x.2.2 10
  map_add' x y:=by simp [Pi.add_apply] <;> ring
  map_smul' c x:=by simp [Pi.smul_apply,smul_eq_mul] <;> ring

theorem obs_state(i:Fin 10):
    obs (state i)=if i.val=9 then 229554758025216 else 0:=by
  fin_cases i <;> norm_num [obs,state]
theorem obs_before(i:ℕ)(hi:i<9):obs (plenary m E i)=0:=by
  rw [stateIter i (by omega),obs_state]
  change (if i=9 then 229554758025216 else (0:ℚ))=0
  rw [if_neg (by omega)]
theorem obs_ninth:obs (plenary m E 9)=229554758025216:=by
  rw [stateIter 9 (by decide),obs_state] <;> norm_num
theorem no_rank9:¬PlenaryAt m weight 9:=by
  rintro ⟨c,hc⟩
  have h:=congrArg obs (hc E weight_E)
  simp only [map_add,map_sum,map_smul,map_zero] at h
  have hz:∑i∈Finset.range 9,c i • obs (plenary m E i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [obs_before i (Finset.mem_range.mp hi),smul_zero]
  rw [hz,add_zero,obs_ninth] at h
  norm_num at h

theorem upper10:PlenaryAt m weight 10:=
  P10NativeGuardOriginal.original_plenary_rank_at_most_ten
    m weight E n0 S conditions (by norm_num) (by norm_num)
    ⟨p,p_idempotent.1,p_idempotent.2⟩

theorem exact_rank10:IsLeast {r:ℕ|PlenaryAt m weight r} 10:=by
  refine ⟨upper10,?_⟩
  intro r hr
  by_contra h
  have h9:r≤9:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h9
  apply no_rank9
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using hr
  | succ k ih=>exact Q0Native.plenary_succ m weight conditions.baric ih

theorem actual_sharp_example:
    Conditions m weight E n0 S ∧
    (∃ p:V,weight p=1∧m p p=p) ∧
    TrainAt m weight 4 ∧ (∀r<4,¬TrainAt m weight r) ∧
    IsLeast {r:ℕ|PlenaryAt m weight r} 10:=
  ⟨conditions,⟨p,p_idempotent.1,p_idempotent.2⟩,rank_exact.1,rank_exact.2,exact_rank10⟩

#print axioms stateStep
#print axioms obs_state
#print axioms no_rank9
#print axioms exact_rank10
#print axioms actual_sharp_example
end P10SharpWitness
