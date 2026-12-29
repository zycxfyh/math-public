import P036F3LiteralRank

/-! UNCOMPILED exact two-step affine orbit with characteristic-three
exceptional word guard; no previous fixed-table .olean required. -/
noncomputable section
namespace P036F3Literal
open Q0Native
open scoped BigOperators

def stepW(u:K)(y:W):W:=-y-J y-u • A y-u • v

theorem square_chart(u:K)(y:W):m (1,u,y) (1,u,y)=(1,-u,stepW u y):=by
  have htwo:(2:K)= -1:=by decide
  apply Prod.ext
  · norm_num [m,product]
  · apply Prod.ext
    · change 1*u+1*u= -u
      have h:(2:K)= -1:=by decide
      linear_combination u*h
    · funext i;fin_cases i <;> simp [m,product,stepW,J,A,v,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring_nf <;> simp only [htwo,mul_neg_one] <;> ring

def Cfun(u:K)(y:W):W:=
  (2:K) • J y+J (J y)+u • (J (A y)-A (J y))-u^2 • A (A y)
def C(u:K):W→ₗ[K]W where
  toFun:=Cfun u
  map_add' x y:=by
    funext i;fin_cases i <;> simp [Cfun,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  map_smul' c y:=by
    funext i;fin_cases i <;> simp [Cfun,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def d(u:K):W:=u • ((2:K) • v+J v)-u^2 • A v

theorem step_two(u:K)(y:W):stepW (-u) (stepW u y)=y+C u y+d u:=by
  funext i;fin_cases i <;>
    simp [stepW,C,Cfun,d,J,A,v,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem square_two(u:K)(y:W):
    m (m (1,u,y) (1,u,y)) (m (1,u,y) (1,u,y))=(1,u,y+C u y+d u):=by
  rw [square_chart u y,square_chart (-u) _,step_two,neg_neg]

theorem C_cubed(u:K)(y:W):C u (C u (C u y))=0:=by
  funext i;fin_cases i <;> simp [C,Cfun,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring

theorem C_square_d(u:K):C u (C u (d u))=u • eu 2+u^2 • eu 0:=by
  have h4:(4:K)=1:=by decide
  have h8:(8:K)= -1:=by decide
  funext i;fin_cases i <;> simp [C,Cfun,d,J,A,v,eu,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring_nf <;> simp only [h4,h8,mul_one,mul_neg_one,neg_neg]

def affineIter(T:W→ₗ[K]W)(d y:W):ℕ→W
  | 0=>y
  | k+1=>affineIter T d y k+T (affineIter T d y k)+d

theorem affine_fourth(T:W→ₗ[K]W)(d y:W):
    affineIter T d y 4-(4:K) • affineIter T d y 3+(6:K) • affineIter T d y 2-
      (4:K) • affineIter T d y 1+affineIter T d y 0=
      T (T (T (T y)))+T (T (T d)):=by
  simp only [affineIter,map_add]
  module

theorem even_iter(u:K)(y:W)(k:ℕ):
    plenary m (1,u,y) (2*k)=(1,u,affineIter (C u) (d u) y k):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 2*(k+1)=2*k+2 by omega]
    change m (m (plenary m (1,u,y) (2*k)) (plenary m (1,u,y) (2*k)))
      (m (plenary m (1,u,y) (2*k)) (plenary m (1,u,y) (2*k)))=
      (1,u,affineIter (C u) (d u) y (k+1))
    rw [ih,square_two] <;> rfl

theorem even_fourth_chart(u:K)(y:W):
    plenary m (1,u,y) 8-(4:K) • plenary m (1,u,y) 6+
      (6:K) • plenary m (1,u,y) 4-(4:K) • plenary m (1,u,y) 2+
      plenary m (1,u,y) 0=0:=by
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
        affineIter (C u) (d u) y 0=0
      rw [affine_fourth,C_cubed u (C u y),C_cubed u (d u),zero_add]

theorem upper8:PlenaryAt m weight 8:=by
  refine ⟨fun i=>if i=0 then 1 else if i=2 then -4 else if i=4 then 6
    else if i=6 then -4 else 0,?_⟩
  rintro ⟨a,u,y⟩ hx
  change a=1 at hx
  subst a
  have h:=even_fourth_chart u y
  norm_num [Finset.sum_range_succ] <;> linear_combination (norm:=module) h

#print axioms C_cubed
#print axioms C_square_d
#print axioms upper8
end P036F3Literal
