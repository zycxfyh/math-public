import P10PeriodTwoCore

/-! UNCOMPILED direct field-uniform lower certificate. Thirteen exact
states of E and a fixed seven-shift integer linear combination reject
a degree-six monic recurrence; the residual is 2^15, not a rank oracle. -/
noncomputable section
namespace P10PeriodTwo
open Q0Native P10SharpField
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

def state(i:Fin 13):V:=![
  (1,1,![0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,-1,![0,0,0,0,0,0,0,0,0,0,2,1]),
  (1,1,![0,0,0,0,0,0,4,2,-4,-2,-4,0]),
  (1,-1,![0,-8,4,-16,-4,-4,4,-2,12,2,6,1]),
  (1,1,![-48,0,-16,-16,-8,-24,8,4,-24,-4,-8,0]),
  (1,-1,![64,144,184,-48,160,-16,8,-4,40,4,10,1]),
  (1,1,![-208,-192,-240,-48,-216,-72,12,6,-60,-6,-12,0]),
  (1,-1,![256,648,732,-96,684,-36,12,-6,84,6,14,1]),
  (1,1,![-544,-768,-864,-96,-816,-144,16,8,-112,-8,-16,0]),
  (1,-1,![640,1696,1840,-160,1760,-64,16,-8,144,8,18,1]),
  (1,1,![-1120,-1920,-2080,-160,-2000,-240,20,10,-180,-10,-20,0]),
  (1,-1,![1280,3480,3700,-240,3580,-100,20,-10,220,10,22,1]),
  (1,1,![-2000,-3840,-4080,-240,-3960,-360,24,12,-264,-12,-24,0])] i

theorem state_zero:state 0=(E:V):=by
  apply Prod.ext
  · norm_num [state,E,p,n0]
  · apply Prod.ext
    · norm_num [state,E,p,n0]
    · funext i;fin_cases i <;> norm_num [state,E,p,n0,Pi.add_apply]

set_option maxHeartbeats 600000 in
theorem state_step(hTwo:(2:K)≠0)(i:Fin 12):
    mNeg (K:=K) (state i.castSucc) (state i.castSucc)=state i.succ:=by
  fin_cases i
  all_goals
    apply Prod.ext
    · norm_num [state,mNeg,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · apply Prod.ext
      · norm_num [state,mNeg,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
          field_simp [hTwo] <;> ring
      · funext j;fin_cases j <;> norm_num [state,mNeg,m,product,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
          field_simp [hTwo] <;> ring

theorem state_iter(hTwo:(2:K)≠0)(j:ℕ)(hj:j<13):
    plenary (mNeg (K:=K)) E j=state ⟨j,hj⟩:=by
  induction j with
  | zero=>exact state_zero.symm
  | succ j ih=>
    have hj':j<13:=by omega
    rw [plenary,ih hj']
    exact state_step hTwo ⟨j,by omega⟩

def coord:V→ₗ[K]K where
  toFun x:=x.2.2 0
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def stateObs(j:ℕ):K:=if h:j<13 then coord (state ⟨j,h⟩) else 0

theorem obs_iter(hTwo:(2:K)≠0)(j:ℕ)(hj:j<13):
    coord (plenary (mNeg (K:=K)) E j)=stateObs j:=by
  rw [state_iter hTwo j hj]
  simp only [stateObs,dif_pos hj]

theorem plenary_add_index(m':Mul K V)(x:V)(i j:ℕ):
    plenary m' (plenary m' x i) j=plenary m' x (i+j):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change m' (plenary m' (plenary m' x i) j) (plenary m' (plenary m' x i) j)=
      m' (plenary m' x (i+j)) (plenary m' x (i+j))
    rw [ih]

theorem weight_iter(hTwo:(2:K)≠0)(i:ℕ):weight (plenary (mNeg (K:=K)) E i)=1:=by
  have hb:Baric mNeg weight:=(P10SharpField.conditions (-1:K) hTwo (neg_ne_zero.mpr one_ne_zero)).baric
  induction i with
  | zero=>exact weight_E
  | succ i ih=>rw [plenary,hb,ih,one_mul]

theorem shifted_eq(hTwo:(2:K)≠0)(c:ℕ→K)
    (hc:∀x:V,weight x=1→plenary mNeg x 6+∑j∈Finset.range 6,c j • plenary mNeg x j=0)
    (i:ℕ)(hi:i≤6):
    stateObs (i+6)+∑j∈Finset.range 6,c j • (stateObs (i+j):K)=0:=by
  have hz:=congrArg coord (hc (plenary mNeg E i) (weight_iter hTwo i))
  simp only [map_add,map_sum,map_smul,map_zero,plenary_add_index] at hz
  have hs:∑j∈Finset.range 6,c j • coord (plenary mNeg E (i+j))=
      ∑j∈Finset.range 6,c j • (stateObs (i+j):K):=by
    apply Finset.sum_congr rfl
    intro j hj
    have hj':j<6:=Finset.mem_range.mp hj
    rw [obs_iter hTwo (i+j) (by omega)]
  rw [hs,obs_iter hTwo (i+6) (by omega)] at hz
  exact hz

theorem no_rank6(hTwo:(2:K)≠0):¬PlenaryAt (mNeg (K:=K)) weight 6:=by
  rintro ⟨c,hc⟩
  have h0:=shifted_eq hTwo c hc 0 (by decide)
  have h1:=shifted_eq hTwo c hc 1 (by decide)
  have h2:=shifted_eq hTwo c hc 2 (by decide)
  have h3:=shifted_eq hTwo c hc 3 (by decide)
  have h4:=shifted_eq hTwo c hc 4 (by decide)
  have h5:=shifted_eq hTwo c hc 5 (by decide)
  have h6:=shifted_eq hTwo c hc 6 (by decide)
  norm_num [stateObs,state,coord,Finset.sum_range_succ,smul_eq_mul] at h0 h1 h2 h3 h4 h5 h6
  have hz:(32768:K)=0:=by
    linear_combination -2465*h0-1668*h1+2391*h2+2280*h3-555*h4-868*h5-139*h6
  have he:(32768:K)=(2:K)^15:=by norm_num
  rw [he] at hz
  exact pow_ne_zero _ hTwo hz

#print axioms state_step
#print axioms shifted_eq
#print axioms no_rank6
end P10PeriodTwo
