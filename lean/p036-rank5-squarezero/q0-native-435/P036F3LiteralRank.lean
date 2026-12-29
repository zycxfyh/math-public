import P036F3LiteralGeneration

/-! UNCOMPILED homogeneous principal identity of the independent F3 model,
and actual failure of the earlier arbitrary-gap word guard. -/
noncomputable section
namespace P036F3Literal
open Q0Native
open scoped BigOperators

def shifted(x z:V):V:=m x z-x.1 • z
def defect(x:V):V:=m x x-x.1 • x
def Hx(a t:K)(z:W):W:=a • J z+t • A z
def dcol(x:V):W:=
  Hx x.1 x.2.1 (x.1 • x.2.2+(2:K) • Hx x.1 x.2.1 x.2.2+
    (2*x.1*x.2.1) • v)+(x.1^2*x.2.1) • v+(x.1*x.2.1) • A x.2.2

theorem shiftedOnW(x:V)(z:W):shifted x (liftW z)=liftW (Hx x.1 x.2.1 z):=by
  apply Prod.ext
  · simp [shifted,m,product,liftW,smul_eq_mul]
  · apply Prod.ext
    · simp [shifted,m,product,liftW,smul_eq_mul]
    · funext i;fin_cases i <;> simp [shifted,m,product,liftW,Hx,J,A,v,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem first_shift(x:V):shifted x (defect x)=liftW (dcol x):=by
  apply Prod.ext
  · simp [shifted,defect,m,product,liftW,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [shifted,defect,m,product,liftW,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;> simp [shifted,defect,m,product,liftW,Hx,dcol,J,A,v,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring <;> exact Or.inl True.intro

/-- The small finite scalar case is exact F3 arithmetic, not sampled
polynomial interpolation. y remains an arbitrary vector. -/
theorem dcol_formula(x:V):
    Hx x.1 x.2.1 (Hx x.1 x.2.1 (dcol x))=
      (x.1*x.2.1^3-x.1^3*x.2.1) •
        ((-2*x.2.2 5+2*x.2.1) • eu 0+x.1 • eu 2):=by
  funext i
  fin_cases i <;>
    simp [Hx,dcol,J,A,v,eu,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring

theorem cube_eq_self(t:K):t^3=t:=by
  fin_cases t
  · change (0:K)^3=0;decide
  · change (1:K)^3=1;decide
  · change (2:K)^3=2;decide
theorem dcol_kill(x:V):Hx x.1 x.2.1 (Hx x.1 x.2.1 (dcol x))=0:=by
  rw [dcol_formula,cube_eq_self x.2.1,cube_eq_self x.1,sub_self,zero_smul]

theorem principal_factored(x:V):shifted x (shifted x (shifted x (defect x)))=0:=by
  rw [first_shift,shiftedOnW,shiftedOnW,dcol_kill,map_zero]

theorem principal5(x:V):
    pp m x 4-((4:K)*weight x) • pp m x 3+
      ((6:K)*(weight x)^2) • pp m x 2-
      ((4:K)*(weight x)^3) • pp m x 1+(weight x)^4 • pp m x 0=0:=by
  have h:=principal_factored x
  have he:defect x=pp m x 1-weight x • pp m x 0:=rfl
  rw [he] at h
  rw [show weight x=x.1 by rfl] at h
  simp only [shifted,map_sub,map_smul,smul_sub,smul_smul,←pp_succ] at h
  change pp m x 4-((4:K)*x.1) • pp m x 3+
      ((6:K)*x.1^2) • pp m x 2-
      ((4:K)*x.1^3) • pp m x 1+x.1^4 • pp m x 0=0
  linear_combination (norm:=module) h

theorem train5:TrainAt m weight 4:=by
  refine ⟨fun i=>if i=3 then -4 else if i=2 then 6 else if i=1 then -4 else 1,?_⟩
  intro x
  have hh:=principal5 x
  rw [pp_zero] at hh
  norm_num [Finset.sum_range_succ] <;> linear_combination (norm:=module) hh

def obsPrincipal:V→ₗ[K]K where
  toFun x:= -x.1+x.2.1-x.2.2 5+x.2.2 4
  map_add' x y:=by simp [Pi.add_apply];ring
  map_smul' t x:=by simp [Pi.smul_apply,smul_eq_mul];ring

theorem ppObs0:obsPrincipal (pp m E 0)=0:=by decide
theorem ppObs1:obsPrincipal (pp m E 1)=0:=by decide
theorem ppObs2:obsPrincipal (pp m E 2)=0:=by decide
theorem ppObs3:obsPrincipal (pp m E 3)=1:=by decide

theorem no_train_four:¬TrainAt m weight 3:=by
  rintro ⟨coeff,hcoeff⟩
  have hz:=congrArg obsPrincipal (hcoeff E)
  simp only [map_add,map_sum,map_smul,map_zero,weight_E,one_pow,mul_one] at hz
  rw [ppObs3] at hz
  have hs:∑i∈Finset.range 3,coeff i • obsPrincipal (pp m E i)=0:=by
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

theorem source_constant_fails:Hx 1 0 (Hx 1 0 ((2:K) • (v+J v)-v))≠0:=by
  intro h
  have hh:=congrFun h 2
  have he:(Hx 1 0 (Hx 1 0 ((2:K) • (v+J v)-v))) 2=2:=by decide
  rw [he] at hh
  exact (by decide : (2:K)≠0) hh

#print axioms principal5
#print axioms rank_exact
#print axioms conditions
#print axioms source_constant_fails
end P036F3Literal
