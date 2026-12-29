import P036F3SplitFullOriginal
import P036F3SplitDimWitness
/- UNCOMPILED actual concrete sharpness on the full common-kernel subclass.
   Reuses the old exact9 model and W-to-S linear equivalence. -/
noncomputable section
namespace P036F3SplitNine
open Q0Native P10NativeChart P036F3PointwiseCert P036F3PointwiseSound

def A0:W→ₗ[K]W where
  toFun:=A
  map_add' x y:=by
    funext i;fin_cases i <;> simp [A,Pi.add_apply] <;> ring
  map_smul' a y:=by
    funext i;fin_cases i <;> simp [A,Pi.smul_apply,smul_eq_mul] <;> ring
def T0:W→ₗ[K]W where
  toFun:=T
  map_add' x y:=by
    funext i;fin_cases i <;> simp [T,Pi.add_apply] <;> ring
  map_smul' a y:=by
    funext i;fin_cases i <;> simp [T,Pi.smul_apply,smul_eq_mul] <;> ring

def liftA:Module.End K S:=W_to_S.toLinearMap.comp (A0.comp W_to_S.symm.toLinearMap)
def liftT:Module.End K S:=W_to_S.toLinearMap.comp (T0.comp W_to_S.symm.toLinearMap)
theorem liftA_eval(y:W):liftA (W_to_S y)=W_to_S (A y):=by simp [liftA,A0]
theorem liftT_eval(y:W):liftT (W_to_S y)=W_to_S (T y):=by simp [liftT,T0]

theorem n_action(y:W):m n (liftW y)=liftW (A y):=by
  apply Prod.ext
  · simp [m,product,n,liftW]
  · apply Prod.ext
    · simp [m,product,n,liftW]
    · funext i;fin_cases i <;> simp [m,product,n,liftW,A,T,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem p_action(y:W):m p (liftW y)=liftW (T y):=by
  apply Prod.ext
  · simp [m,product,p,liftW]
  · apply Prod.ext
    · simp [m,product,p,liftW]
    · funext i;fin_cases i <;> simp [m,product,p,liftW,A,T,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def concreteChart:Chart m n p S where
  ε:=1
  v:=W_to_S v
  w:=0
  A:=liftA
  T:=liftT
  pn:=by
    change m p n=(1:K) • n+liftW v
    apply Prod.ext
    · decide
    · apply Prod.ext
      · decide
      · funext i;fin_cases i <;> decide
  nn:=by
    change m n n=0
    apply Prod.ext
    · decide
    · apply Prod.ext
      · decide
      · funext i;fin_cases i <;> decide
  actionA:=by
    intro y
    obtain ⟨z,rfl⟩:=W_to_S.surjective y
    rw [liftA_eval]
    change liftW (A z)=m n (liftW z)
    exact (n_action z).symm
  actionT:=by
    intro y
    obtain ⟨z,rfl⟩:=W_to_S.surjective y
    rw [liftT_eval]
    change liftW (T z)=m p (liftW z)
    exact (p_action z).symm

theorem plus_vec (y:W):T (T y+A y)+A (T y+A y)=y:=by
  have h2:(2:K)=-1:=by decide
  have h3:(3:K)=0:=by decide
  funext i;fin_cases i <;> simp [T,A,Pi.add_apply] <;> ring
  all_goals simp only [h2,h3,mul_zero,mul_neg_one,neg_neg] <;> ring
theorem minus_vec (y:W):T (T y-A y)-A (T y-A y)=y:=by
  have h2:(2:K)=-1:=by decide
  have h3:(3:K)=0:=by decide
  funext i;fin_cases i <;> simp [T,A,Pi.sub_apply] <;> ring
  all_goals simp only [h2,h3,mul_zero,mul_neg_one,neg_neg] <;> ring

theorem plus_action(y:W):(concreteChart.T+concreteChart.A) (W_to_S y)=W_to_S (T y+A y):=by
  simp [concreteChart,LinearMap.add_apply,liftT_eval,liftA_eval]
theorem minus_action(y:W):(concreteChart.T-concreteChart.A) (W_to_S y)=W_to_S (T y-A y):=by
  simp [concreteChart,LinearMap.sub_apply,liftT_eval,liftA_eval]

theorem concrete_plus_square:(concreteChart.T+concreteChart.A)^2=1:=by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩:=W_to_S.surjective x
  rw [pow_two,Module.End.mul_apply,plus_action,plus_action,plus_vec,Module.End.one_apply]
theorem concrete_minus_square:(concreteChart.T-concreteChart.A)^2=1:=by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩:=W_to_S.surjective x
  rw [pow_two,Module.End.mul_apply,minus_action,minus_action,minus_vec,Module.End.one_apply]

theorem concrete_kernel:
    ev (concreteChart.T+concreteChart.A) (Ppoly 2 0)=0 ∧
    ev (concreteChart.T-concreteChart.A) (Ppoly 2 0)=0:=by
  have hz:(sc (0:F):Module.End K S)=0:=by simp [sc]
  have h2:(sc (2:F):Module.End K S)= -1:=by
    rw [show (2:F)=-1 by decide];simp [sc]
  constructor
  · rw [eval_quad,hz,zero_mul,add_zero,h2,←pow_two,concrete_plus_square]
    apply LinearMap.ext
    intro x
    change x + -x=0
    exact add_neg_cancel x
  · rw [eval_quad,hz,zero_mul,add_zero,h2,←pow_two,concrete_minus_square]
    apply LinearMap.ext
    intro x
    change x + -x=0
    exact add_neg_cancel x

theorem witness_full_kernel_exact_nine:
    Conditions m weight E n S ∧ (weight p=1∧m p p=p) ∧
    concreteChart.ε=1 ∧
    (ev (concreteChart.T+concreteChart.A) (Ppoly 2 0)=0 ∧
      ev (concreteChart.T-concreteChart.A) (Ppoly 2 0)=0)∧
    IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  ⟨conditions,p_idempotent,rfl,concrete_kernel,exact9⟩

#print axioms concrete_kernel
#print axioms witness_full_kernel_exact_nine
end P036F3SplitNine
