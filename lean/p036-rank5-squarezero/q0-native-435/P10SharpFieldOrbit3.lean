import P10SharpFieldRank

/-! UNCOMPILED field-general integer orbit for q=3.
These are the same exact table values, not a native_decide oracle. -/
noncomputable section
namespace P10SharpField
open Q0Native
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "V"=>VSpace K
def state3(i:Fin 10):V:=![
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
theorem state3_zero:state3 0=(E:V):=by
  apply Prod.ext
  · norm_num [state3,E,p,n0]
  · apply Prod.ext
    · norm_num [state3,E,p,n0]
    · funext i;fin_cases i <;> norm_num [state3,E,p,n0,Pi.add_apply]
theorem state3_step(hTwo:(2:K)≠0)(i:Fin 9):
    m (1:K) (state3 i.castSucc) (state3 i.castSucc)=state3 i.succ:=by
  fin_cases i
  all_goals
    apply Prod.ext
    · norm_num [state3,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · apply Prod.ext
      · norm_num [state3,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring
      · funext j;fin_cases j <;> norm_num [state3,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring
theorem state3_iter(hTwo:(2:K)≠0)(j:ℕ)(hj:j<10):
    plenary (m (1:K)) E j=state3 ⟨j,hj⟩:=by
  induction j with
  | zero=>exact state3_zero.symm
  | succ j ih=>
    have hj':j<10:=by omega
    rw [plenary,ih hj']
    exact state3_step hTwo ⟨j,by omega⟩
def obs3:V→ₗ[K]K where
  toFun x:=(-3188646:K)*x.1+(3188646:K)*x.2.1+(1254557928:K)*x.2.2 0+(-313689987:K)*x.2.2 1+(3032865562:K)*x.2.2 2+(268649771:K)*x.2.2 3+(-2719178617:K)*x.2.2 4+(-57656547:K)*x.2.2 5+(1062882:K)*x.2.2 6+(-3188646:K)*x.2.2 10
  map_add' x y:=by simp [Pi.add_apply] <;> ring
  map_smul' c x:=by simp [Pi.smul_apply,smul_eq_mul] <;> ring
theorem obs3_state(i:Fin 10):
    obs3 (state3 i)=if i.val=9 then (229554758025216:K) else 0:=by
  fin_cases i <;> norm_num [obs3,state3] <;> ring
theorem obs3_before(hTwo:(2:K)≠0)(i:ℕ)(hi:i<9):
    obs3 (plenary (m (1:K)) E i)=0:=by
  rw [state3_iter hTwo i (by omega),obs3_state]
  change (if i=9 then (229554758025216:K) else 0)=0
  rw [if_neg (by omega)]
theorem obs3_ninth(hTwo:(2:K)≠0):
    obs3 (plenary (m (1:K)) E 9)=(229554758025216:K):=by
  rw [state3_iter hTwo 9 (by decide),obs3_state] <;> norm_num
theorem no_rank9_3(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(h13:(13:K)≠0):
    ¬PlenaryAt (m (1:K)) weight 9:=by
  have hn:(13:K)≠0:=h13
  have hlead:(229554758025216:K)≠0:=by
    rw [show (229554758025216:K)=(2:K)^16*(3:K)^13*(13:K)^3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hTwo) (pow_ne_zero _ hThree)) (pow_ne_zero _ hn)
  rintro ⟨cc,hcc⟩
  have h:=congrArg obs3 (hcc E weight_E)
  simp only [map_add,map_sum,map_smul,map_zero] at h
  have hz:∑i∈Finset.range 9,cc i • obs3 (plenary (m (1:K)) E i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [obs3_before hTwo i (Finset.mem_range.mp hi),smul_zero]
  rw [hz,add_zero,obs3_ninth hTwo] at h
  exact hlead h
#print axioms state3_step
#print axioms obs3_ninth
#print axioms no_rank9_3
end P10SharpField
