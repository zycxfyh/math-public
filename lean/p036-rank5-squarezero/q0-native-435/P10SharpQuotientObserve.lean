import P10SharpQuotientMap
import P10SharpFieldOrbit3

/-! UNCOMPILED descending rank and plenary observations.
Only four principal scaled states are new; the certified ten plenary
states and the integer observation are reused by theorem, not regenerated. -/
noncomputable section
namespace P10SharpQuotient
open Q0Native
open scoped BigOperators

abbrev oldObs:V12→ₗ[ℚ]ℚ:=P10SharpField.obs3
def L:W12→ₗ[ℚ]ℚ:=oldObs.comp P10SharpField.liftW

theorem L_descends(y:W12):L (sect (proj y))=L y:=by
  norm_num [L,oldObs,P10SharpField.obs3,P10SharpField.liftW,proj,sect,projectFun,sectionFun] <;> ring
theorem LJ_descends(y:W12):L (P10SharpField.J (sect (proj y)))=L (P10SharpField.J y):=by
  calc
    _=L (sect (proj (P10SharpField.J (sect (proj y))))) := (L_descends _).symm
    _=L (sect (proj (P10SharpField.J y))) := by rw [←proj_J]
    _=L (P10SharpField.J y) := L_descends _

theorem obs_split(x:V12):oldObs x=(-3188646:ℚ)*x.1+3188646*x.2.1+L x.2.2:=by
  norm_num [L,oldObs,P10SharpField.obs3,P10SharpField.liftW] <;> ring

def obs9:V9→ₗ[ℚ]ℚ:=oldObs.comp g
theorem obs_descends(x:V12):obs9 (f x)=oldObs x:=by
  change oldObs (g (f x))=oldObs x
  rw [obs_split,obs_split]
  change (-3188646:ℚ)*x.1+3188646*x.2.1+L (sect (proj x.2.2))=
    (-3188646:ℚ)*x.1+3188646*x.2.1+L x.2.2
  rw [L_descends]

def rankObs:V12→ₗ[ℚ]ℚ where
  toFun x:=(-1190181050491302:ℚ)*x.1+1190181050491302*x.2.1+
    373255937*L x.2.2-708588*L (P10SharpField.J x.2.2)
  map_add' x y:=by
    simp [L,oldObs,P10SharpField.obs3,P10SharpField.liftW,P10SharpField.J,Pi.add_apply] <;> ring
  map_smul' c x:=by
    simp [L,oldObs,P10SharpField.obs3,P10SharpField.liftW,P10SharpField.J,Pi.smul_apply,smul_eq_mul] <;> ring

def rankObs9:V9→ₗ[ℚ]ℚ:=rankObs.comp g
theorem rank_obs_descends(x:V12):rankObs9 (f x)=rankObs x:=by
  change (-1190181050491302:ℚ)*x.1+1190181050491302*x.2.1+
    373255937*L (sect (proj x.2.2))-708588*L (P10SharpField.J (sect (proj x.2.2)))=
    (-1190181050491302:ℚ)*x.1+1190181050491302*x.2.1+
    373255937*L x.2.2-708588*L (P10SharpField.J x.2.2)
  rw [L_descends,LJ_descends]

def principalState(i:Fin 4):V12:=![
  (1,1,![0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,6,![0,0,0,0,0,0,0,0,0,0,4,2]),
  (4,24,![0,0,0,0,0,0,8,4,8,4,28,18]),
  (8,84,![0,16,8,0,8,-8,80,48,80,48,140,102])] i

theorem principalState_zero:principalState 0=E12:=by
  apply Prod.ext
  · norm_num [principalState,E12,P10SharpField.E,P10SharpField.p,P10SharpField.n0]
  · apply Prod.ext
    · norm_num [principalState,E12,P10SharpField.E,P10SharpField.p,P10SharpField.n0]
    · funext i;fin_cases i <;> norm_num [principalState,E12,P10SharpField.E,P10SharpField.p,P10SharpField.n0,Pi.add_apply]

theorem principalState_step(i:Fin 3):(2:ℚ) • m12 E12 (principalState i.castSucc)=principalState i.succ:=by
  fin_cases i
  all_goals
    apply Prod.ext
    · norm_num [principalState,m12,E12,P10SharpField.m,P10SharpField.product,P10SharpField.E,P10SharpField.p,P10SharpField.n0,
        P10SharpField.eps,P10SharpField.T,P10SharpField.A,P10SharpField.J,P10SharpField.v,P10SharpField.w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · apply Prod.ext
      · norm_num [principalState,m12,E12,P10SharpField.m,P10SharpField.product,P10SharpField.E,P10SharpField.p,P10SharpField.n0,
          P10SharpField.eps,P10SharpField.T,P10SharpField.A,P10SharpField.J,P10SharpField.v,P10SharpField.w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      · funext j;fin_cases j <;> norm_num [principalState,m12,E12,P10SharpField.m,P10SharpField.product,P10SharpField.E,P10SharpField.p,P10SharpField.n0,
          P10SharpField.eps,P10SharpField.T,P10SharpField.A,P10SharpField.J,P10SharpField.v,P10SharpField.w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem principalState_iter(j:ℕ)(hj:j<4):
    ((2:ℚ)^j) • pp m12 E12 j=principalState ⟨j,hj⟩:=by
  induction j with
  | zero=>simpa using principalState_zero.symm
  | succ j ih=>
    have hj':j<4:=by omega
    have hs:=principalState_step ⟨j,by omega⟩
    change (2:ℚ) • m12 E12 (principalState ⟨j,hj'⟩)=principalState ⟨j+1,hj⟩ at hs
    rw [←hs,←ih hj',pp_succ,map_smul,smul_smul,pow_succ]
    rw [mul_comm ((2:ℚ)^j) 2]

theorem rankObs_state(i:Fin 4):
    rankObs (principalState i)=if i.val=3 then (-722641390518300336:ℚ) else 0:=by
  fin_cases i <;> norm_num [principalState,rankObs,L,oldObs,P10SharpField.obs3,P10SharpField.liftW,P10SharpField.J]

theorem rank_before(i:ℕ)(hi:i<3):rankObs (pp m12 E12 i)=0:=by
  have h:=congrArg rankObs (principalState_iter i (by omega))
  rw [map_smul,rankObs_state] at h
  change ((2:ℚ)^i)*rankObs (pp m12 E12 i)=(if i=3 then (-722641390518300336:ℚ) else 0) at h
  rw [if_neg (by omega)] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))

theorem rank_third_nonzero:rankObs (pp m12 E12 3)≠0:=by
  intro hz
  have h:=congrArg rankObs (principalState_iter 3 (by decide))
  rw [map_smul,rankObs_state,hz,smul_zero] at h
  norm_num at h

#print axioms obs_descends
#print axioms rank_obs_descends
#print axioms principalState_step
#print axioms rank_before
#print axioms rank_third_nonzero
end P10SharpQuotient
