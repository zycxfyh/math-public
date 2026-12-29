import P036F3SplitNineGeneration
/- UNCOMPILED homogeneous principal5 for the new split quadratic row.
   Symbolic factor a^3 u−a u^3 vanishes exactly in F3. -/
noncomputable section
namespace P036F3SplitNine
open Q0Native
open scoped BigOperators
def J0 (y:W):W:=T y-y
def Hx (a u:K)(z:W):W:=a • J0 z+u • A z
def shifted (x z:V):V:=m x z-x.1 • z
def defect (x:V):V:=m x x-x.1 • x
def dcol (x:V):W:=
  Hx x.1 x.2.1 (x.1 • x.2.2+(2:K) • Hx x.1 x.2.1 x.2.2+
    (2*x.1*x.2.1) • v)+(x.1^2*x.2.1) • v+(x.1*x.2.1) • A x.2.2
theorem shiftedOnW (x:V)(z:W):shifted x (liftW z)=liftW (Hx x.1 x.2.1 z):=by
  apply Prod.ext
  · simp [shifted,m,product,liftW,smul_eq_mul]
  · apply Prod.ext
    · simp [shifted,m,product,liftW,smul_eq_mul]
    · funext i;fin_cases i <;> simp [shifted,m,product,liftW,Hx,J0,T,A,v,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem first_shift (x:V):shifted x (defect x)=liftW (dcol x):=by
  apply Prod.ext
  · simp [shifted,defect,m,product,liftW,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [shifted,defect,m,product,liftW,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;> simp [shifted,defect,m,product,liftW,Hx,dcol,J0,T,A,v,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem dcol_formula (x:V):
    Hx x.1 x.2.1 (Hx x.1 x.2.1 (dcol x))+(2*x.1) • Hx x.1 x.2.1 (dcol x)=
      (x.1^3*x.2.1-x.1*x.2.1^3) •
        ((x.2.2 3-x.2.1) • eu 0+x.1 • eu 1):=by
  have h2:(2:K)=-1:=by decide
  have h4:(4:K)=1:=by decide
  have h6:(6:K)=0:=by decide
  have h12:(12:K)=0:=by decide
  funext i;fin_cases i <;>
    simp [Hx,dcol,J0,T,A,v,eu,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring
  all_goals simp only [h2,h4,h6,h12,mul_zero,sub_zero,mul_one,mul_neg_one,neg_neg] <;> ring

theorem cube_eq_self (t:K):t^3=t:=by
  fin_cases t
  · change (0:K)^3=0;decide
  · change (1:K)^3=1;decide
  · change (2:K)^3=2;decide
theorem dcol_kill (x:V):
    Hx x.1 x.2.1 (Hx x.1 x.2.1 (dcol x))+(2*x.1) • Hx x.1 x.2.1 (dcol x)=0:=by
  rw [dcol_formula,cube_eq_self x.2.1,cube_eq_self x.1,sub_self,zero_smul]

theorem principal_factored (x:V):
    shifted x (shifted x (shifted x (defect x)))+
      (2*x.1) • shifted x (shifted x (defect x))=0:=by
  simp only [first_shift,shiftedOnW,←map_smul,←map_add,dcol_kill,map_zero]
theorem principal5 (x:V):
    pp m x 4-((2:K)*weight x) • pp m x 3+
      ((2:K)*(weight x)^3) • pp m x 1-(weight x)^4 • pp m x 0=0:=by
  have h:=principal_factored x
  have he:defect x=pp m x 1-weight x • pp m x 0:=rfl
  rw [he] at h
  rw [show weight x=x.1 by rfl] at h
  simp only [shifted,map_sub,map_smul,smul_sub,smul_smul,←pp_succ] at h
  change pp m x 4-((2:K)*x.1) • pp m x 3+
      ((2:K)*x.1^3) • pp m x 1-x.1^4 • pp m x 0=0
  linear_combination (norm:=module) h
theorem train5:TrainAt m weight 4:=by
  refine ⟨fun i=>if i=3 then -2 else if i=2 then 0 else if i=1 then 2 else -1,?_⟩
  intro x
  have hh:=principal5 x
  rw [pp_zero] at hh
  norm_num [Finset.sum_range_succ] <;> linear_combination (norm:=module) hh

def xPrincipal:V:=(1,1,eu 1)
def obsPrincipal:V→ₗ[K]K where
  toFun x:=2*x.1+x.2.1+x.2.2 0
  map_add' x y:=by simp [Pi.add_apply];ring
  map_smul' t x:=by simp [Pi.smul_apply,smul_eq_mul];ring
theorem pxWeight:weight xPrincipal=1:=by decide
theorem ppObs0:obsPrincipal (pp m xPrincipal 0)=0:=by decide
theorem ppObs1:obsPrincipal (pp m xPrincipal 1)=0:=by decide
theorem ppObs2:obsPrincipal (pp m xPrincipal 2)=0:=by decide
theorem ppObs3:obsPrincipal (pp m xPrincipal 3)=1:=by decide
theorem no_train_four:¬TrainAt m weight 3:=by
  rintro ⟨coeff,hcoeff⟩
  have hz:=congrArg obsPrincipal (hcoeff xPrincipal)
  simp only [map_add,map_sum,map_smul,map_zero,pxWeight,one_pow,mul_one] at hz
  rw [ppObs3] at hz
  have hs:∑i∈Finset.range 3,coeff i • obsPrincipal (pp m xPrincipal i)=0:=by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,ppObs0,ppObs1,ppObs2]
    simp
  rw [hs,add_zero] at hz
  exact one_ne_zero hz
theorem rank_exact:TrainAt m weight 4∧∀r<4,¬TrainAt m weight r:=by
  refine ⟨train5,?_⟩
  intro r hr h
  have h3:r≤3:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h3
  have hp:TrainAt m weight (r+k):=by
    clear hk
    induction k with
    | zero=>simpa using h
    | succ k ih=>exact train_succ m weight ih
  exact no_train_four (Eq.mp (congrArg (fun i:ℕ=>TrainAt m weight i) hk.symm) hp)

theorem conditions:Conditions m weight E n S:=by
  refine ⟨split,product_comm,?_,?_,?_,?_,generated,⟨4,le_rfl,train5⟩⟩
  · intro x y;rfl
  · intro x hx
    exact ⟨by simp [m,product,hx.1],by simp [m,product,E,p,n,hx.1,hx.2]⟩
  · intro x hx y hy
    have hx0:x.1=0:=hx
    have hy0:y.1=0:=hy
    exact ⟨by simp [m,product,hx0],by simp [m,product,hx0,hy0]⟩
  · intro x hx y hy
    apply Prod.ext
    · simp [m,product,hx.1]
    · apply Prod.ext
      · simp [m,product,hx.1,hx.2,hy.1,hy.2]
      · simp [m,product,hx.1,hx.2,hy.1,hy.2]
#print axioms principal5
#print axioms rank_exact
#print axioms conditions
end P036F3SplitNine
