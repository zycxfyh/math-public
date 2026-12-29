import P10SharpFieldRank

/-! UNCOMPILED field-general integer orbit for q=2.
These are the same exact table values, not a native_decide oracle. -/
noncomputable section
namespace P10SharpField
open Q0Native
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "V"=>VSpace K
def state2(i:Fin 10):V:=![
  (1,1,![0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,2,![0,0,0,0,0,0,0,0,0,0,2,1]),
  (1,4,![0,0,0,0,0,0,4,2,2,1,8,6]),
  (1,8,![0,16,4,-4,2,-7,40,28,12,8,24,28]),
  (1,16,![12,156,-124,-64,-164,-102,272,280,48,44,64,120]),
  (1,32,![352,-1224,-5432,-624,-5936,-928,1568,2480,160,208,160,496]),
  (1,64,![6224,-61632,-113568,-4800,-118752,-6768,8256,20832,480,912,384,2016]),
  (1,128,![86464,-1213248,-1787136,-32064,-1835040,-43344,41088,170688,1344,3840,896,8128]),
  (1,256,![1042880,-18115776,-24031296,-195072,-24447936,-254880,196864,1381760,3584,15808,2048,32640]),
  (1,512,![11481088,-234167168,-292348544,-1110784,-295846912,-1411456,918016,11119360,9216,64256,4608,130816])] i
theorem state2_zero:state2 0=(E:V):=by
  apply Prod.ext
  · norm_num [state2,E,p,n0]
  · apply Prod.ext
    · norm_num [state2,E,p,n0]
    · funext i;fin_cases i <;> norm_num [state2,E,p,n0,Pi.add_apply]
set_option maxHeartbeats 400000 in
theorem state2_step(hTwo:(2:K)≠0)(i:Fin 9):
    m (1/2:K) (state2 i.castSucc) (state2 i.castSucc)=state2 i.succ:=by
  fin_cases i
  all_goals
    apply Prod.ext
    · norm_num [state2,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · apply Prod.ext
      · norm_num [state2,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring
      · funext j;fin_cases j <;> norm_num [state2,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring
theorem state2_iter(hTwo:(2:K)≠0)(j:ℕ)(hj:j<10):
    plenary (m (1/2:K)) E j=state2 ⟨j,hj⟩:=by
  induction j with
  | zero=>exact state2_zero.symm
  | succ j ih=>
    have hj':j<10:=by omega
    rw [plenary,ih hj']
    exact state2_step hTwo ⟨j,by omega⟩
def obs2:V→ₗ[K]K where
  toFun x:=(-65536:K)*x.1+(65536:K)*x.2.1+(6489924:K)*x.2.2 0+(-2172296:K)*x.2.2 1+(17433418:K)*x.2.2 2+(2423925:K)*x.2.2 3+(-15261710:K)*x.2.2 4+(-702072:K)*x.2.2 5+(16384:K)*x.2.2 6+(-32768:K)*x.2.2 10
  map_add' x y:=by simp [Pi.add_apply] <;> ring
  map_smul' c x:=by simp [Pi.smul_apply,smul_eq_mul] <;> ring
theorem obs2_state(i:Fin 10):
    obs2 (state2 i)=if i.val=9 then (606928896:K) else 0:=by
  fin_cases i <;> norm_num [obs2,state2] <;> ring
theorem obs2_before(hTwo:(2:K)≠0)(i:ℕ)(hi:i<9):
    obs2 (plenary (m (1/2:K)) E i)=0:=by
  rw [state2_iter hTwo i (by omega),obs2_state]
  change (if i=9 then (606928896:K) else 0)=0
  rw [if_neg (by omega)]
theorem obs2_ninth(hTwo:(2:K)≠0):
    obs2 (plenary (m (1/2:K)) E 9)=(606928896:K):=by
  rw [state2_iter hTwo 9 (by decide),obs2_state] <;> norm_num
theorem no_rank9_2(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(h13:(13:K)=0):
    ¬PlenaryAt (m (1/2:K)) weight 9:=by
  have hn:(7:K)≠0:=by
    intro hz
    have he:(7:K)*2=13+1:=by ring
    rw [hz,zero_mul,h13,zero_add] at he
    exact zero_ne_one he
  have hlead:(606928896:K)≠0:=by
    rw [show (606928896:K)=(2:K)^16*(3:K)^3*(7:K)^3 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hTwo) (pow_ne_zero _ hThree)) (pow_ne_zero _ hn)
  rintro ⟨cc,hcc⟩
  have h:=congrArg obs2 (hcc E weight_E)
  simp only [map_add,map_sum,map_smul,map_zero] at h
  have hz:∑i∈Finset.range 9,cc i • obs2 (plenary (m (1/2:K)) E i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [obs2_before hTwo i (Finset.mem_range.mp hi),smul_zero]
  rw [hz,add_zero,obs2_ninth hTwo] at h
  exact hlead h
#print axioms state2_step
#print axioms obs2_ninth
#print axioms no_rank9_2
end P10SharpField
