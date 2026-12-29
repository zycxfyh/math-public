import P10PeriodTwoCore

/-! UNCOMPILED finite affine differences give the literal degree-seven
iteration identity for the period-two quotient table. No interpolation. -/
noncomputable section
namespace P10PeriodTwo
open Q0Native P10SharpField
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

def affineIter(T:W→ₗ[K]W)(d y:W):ℕ→W
  | 0=>y
  | k+1=>affineIter T d y k+T (affineIter T d y k)+d

theorem affine_third(T:W→ₗ[K]W)(d y:W):
    affineIter T d y 3-(3:K) • affineIter T d y 2+
      (3:K) • affineIter T d y 1-affineIter T d y 0=
      T (T (T y))+T (T d):=by
  simp only [affineIter,map_add]
  module

theorem even_iter(hTwo:(2:K)≠0)(u:K)(y:W)(k:ℕ):
    plenary mNeg (1,u,y) (2*k)=(1,u,affineIter (C u) (d u) y k):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 2*(k+1)=2*k+2 by omega]
    change mNeg (K:=K) (mNeg (K:=K) (plenary mNeg (1,u,y) (2*k)) (plenary mNeg (1,u,y) (2*k)))
      (mNeg (K:=K) (plenary mNeg (1,u,y) (2*k)) (plenary mNeg (1,u,y) (2*k)))=
      (1,u,affineIter (C u) (d u) y (k+1))
    rw [ih,square_two hTwo] <;> rfl

def evenThird(x:V):V:=
    plenary mNeg x 6-(3:K) • plenary mNeg x 4+
      (3:K) • plenary mNeg x 2-plenary mNeg x 0

theorem even_third_chart(hTwo:(2:K)≠0)(u:K)(y:W):
    evenThird (1,u,y)=(0,0,(-64*u^3) • Hvec):=by
  unfold evenThird
  have h6:=even_iter hTwo u y 3
  have h4:=even_iter hTwo u y 2
  have h2:=even_iter hTwo u y 1
  have h0:=even_iter hTwo u y 0
  change plenary mNeg (1,u,y) 6=(1,u,affineIter (C u) (d u) y 3) at h6
  change plenary mNeg (1,u,y) 4=(1,u,affineIter (C u) (d u) y 2) at h4
  change plenary mNeg (1,u,y) 2=(1,u,affineIter (C u) (d u) y 1) at h2
  change plenary mNeg (1,u,y) 0=(1,u,affineIter (C u) (d u) y 0) at h0
  rw [h6,h4,h2,h0]
  apply Prod.ext
  · change (1:K)-3*1+3*1-1=0
    ring
  · apply Prod.ext
    · change u-3*u+3*u-u=0
      ring
    · change affineIter (C u) (d u) y 3-(3:K) • affineIter (C u) (d u) y 2+
        (3:K) • affineIter (C u) (d u) y 1-affineIter (C u) (d u) y 0=(-64*u^3) • Hvec
      rw [affine_third,C_cubed,C_square_d,zero_add]

theorem odd_cancels(hTwo:(2:K)≠0)(u:K)(y:W):
    evenThird (mNeg (K:=K) (1,u,y) (1,u,y))+evenThird (1,u,y)=0:=by
  rw [square_chart hTwo,even_third_chart hTwo (-u),even_third_chart hTwo u]
  apply Prod.ext
  · simp
  · apply Prod.ext
    · simp
    · change ((-64*(-u)^3) • (Hvec:W))+((-64*u^3) • Hvec)=0
      module

theorem upper7(hTwo:(2:K)≠0):PlenaryAt (mNeg (K:=K)) weight 7:=by
  refine ⟨fun i=>if i=0 then -1 else if i=1 then -1 else if i=2 then 3
    else if i=3 then 3 else if i=4 then -3 else if i=5 then -3 else 1,?_⟩
  rintro ⟨a,u,y⟩ hx
  change a=1 at hx
  subst a
  have h:=odd_cancels hTwo u y
  simp only [evenThird,plenary_shift] at h
  norm_num [Finset.sum_range_succ] <;> linear_combination (norm:=module) h

#print axioms affine_third
#print axioms even_third_chart
#print axioms upper7
end P10PeriodTwo
