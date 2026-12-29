import P036F3SplitNineRank
/- UNCOMPILED literal affine two-step recurrence for the split-row table.
   The fourth even difference is nonzero but parity invariant, giving9. -/
noncomputable section
namespace P036F3SplitNine
open Q0Native
open scoped BigOperators
def stepW (u:K)(y:W):W:= -T y-u • A y-u • v
theorem square_chart (u:K)(y:W):m (1,u,y) (1,u,y)=(1,-u,stepW u y):=by
  have htwo:(2:K)= -1:=by decide
  apply Prod.ext
  · norm_num [m,product]
  · apply Prod.ext
    · change 1*u+1*u= -u
      linear_combination u*htwo
    · funext i;fin_cases i <;> simp [m,product,stepW,T,A,v,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;> ring_nf <;> simp only [htwo,mul_neg_one] <;> ring

def Cfun (u:K)(y:W):W:=(1+u^2) • Jd (Jd y)+u • Jd y
def C (u:K):W→ₗ[K]W where
  toFun:=Cfun u
  map_add' x y:=by
    funext i;fin_cases i <;> simp [Cfun,Jd,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  map_smul' c y:=by
    funext i;fin_cases i <;> simp [Cfun,Jd,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
def d (u:K):W:=u • (T v+v)-u^2 • A v
theorem step_two (u:K)(y:W):stepW (-u) (stepW u y)=y+C u y+d u:=by
  have h3:(3:K)=0:=by decide
  have h2:(2:K)= -1:=by decide
  funext i;fin_cases i <;>
    simp [stepW,C,Cfun,d,T,A,Jd,v,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;>
    ring
  all_goals simp only [h3,h2,mul_zero,sub_zero,mul_neg_one,neg_neg] <;> ring
theorem square_two (u:K)(y:W):
    m (m (1,u,y) (1,u,y)) (m (1,u,y) (1,u,y))=(1,u,y+C u y+d u):=by
  rw [square_chart u y,square_chart (-u) _,step_two,neg_neg]
theorem C_fourth (u:K)(y:W):C u (C u (C u (C u y)))=0:=by
  funext i;fin_cases i <;> simp [C,Cfun,Jd,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring
theorem C_cube_d (u:K):C u (C u (C u (d u)))= -(u^2) • eu 0:=by
  fin_cases u <;> funext i <;> fin_cases i <;> decide

-- Generalizes the existing Fin6-only affine fourth lemma to any F3 module.
def affineIter {U:Type*}[AddCommGroup U][Module K U]
    (L:U→ₗ[K]U)(b y:U):Nat→U
  | 0=>y
  | k+1=>affineIter L b y k+L (affineIter L b y k)+b

theorem affine_fourth {U:Type*}[AddCommGroup U][Module K U](L:U→ₗ[K]U)(b y:U):
    affineIter L b y 4-(4:K) • affineIter L b y 3+(6:K) • affineIter L b y 2-
      (4:K) • affineIter L b y 1+affineIter L b y 0=
      L (L (L (L y)))+L (L (L b)):=by
  simp only [affineIter,map_add]
  module

theorem even_iter (u:K)(y:W)(k:Nat):
    plenary m (1,u,y) (2*k)=(1,u,affineIter (C u) (d u) y k):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 2*(k+1)=2*k+2 by omega]
    change m (m (plenary m (1,u,y) (2*k)) (plenary m (1,u,y) (2*k)))
      (m (plenary m (1,u,y) (2*k)) (plenary m (1,u,y) (2*k)))=
      (1,u,affineIter (C u) (d u) y (k+1))
    rw [ih,square_two] <;> rfl

theorem even_fourth_chart (u:K)(y:W):
    plenary m (1,u,y) 8-(4:K) • plenary m (1,u,y) 6+
      (6:K) • plenary m (1,u,y) 4-(4:K) • plenary m (1,u,y) 2+
      plenary m (1,u,y) 0=liftW (-(u^2) • eu 0):=by
  have h8:=even_iter u y 4
  have h6:=even_iter u y 3
  have h4:=even_iter u y 2
  have h2:=even_iter u y 1
  have h0:=even_iter u y 0
  change plenary m (1,u,y) 8=(1,u,affineIter (C u) (d u) y 4) at h8
  change plenary m (1,u,y) 6=(1,u,affineIter (C u) (d u) y 3) at h6
  change plenary m (1,u,y) 4=(1,u,affineIter (C u) (d u) y 2) at h4
  change plenary m (1,u,y) 2=(1,u,affineIter (C u) (d u) y 1) at h2
  change plenary m (1,u,y) 0=(1,u,affineIter (C u) (d u) y 0) at h0
  rw [h8,h6,h4,h2,h0]
  apply Prod.ext
  · change (1:K)-4*1+6*1-4*1+1=0
    ring
  · apply Prod.ext
    · change u-4*u+6*u-4*u+u=0
      ring
    · change affineIter (C u) (d u) y 4-(4:K) • affineIter (C u) (d u) y 3+
        (6:K) • affineIter (C u) (d u) y 2-(4:K) • affineIter (C u) (d u) y 1+
        affineIter (C u) (d u) y 0= -(u^2) • eu 0
      rw [affine_fourth,C_fourth,C_cube_d,zero_add]

def coeff9 (i:Nat):K:=
  [-1,1,4,-4,-6,6,4,-4,-1].getD i 0
theorem upper9:PlenaryAt m weight 9:=by
  refine ⟨coeff9,?_⟩
  rintro ⟨a,u,y⟩ ha
  change a=1 at ha
  subst a
  have hEven:=even_fourth_chart u y
  have hOdd:=even_fourth_chart (-u) (stepW u y)
  rw [←square_chart u y] at hOdd
  simp only [plenary_shift,neg_sq] at hOdd
  norm_num [coeff9,Finset.sum_range_succ] <;>
    linear_combination (norm:=module) hOdd-hEven

#print axioms affine_fourth
#print axioms upper9
end P036F3SplitNine
