import P10SharpFieldRank

/-! UNCOMPILED fixed-table period-two quotient c=-1. This is specific
to the already certified J,A table, not all q=-1 algebras. -/
noncomputable section
namespace P10PeriodTwo
open Q0Native P10SharpField
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

abbrev mNeg:Mul K V:=m (-1:K)
def stepW(u:K)(y:W):W:=-y-(2:K) • J y-(2*u) • A y+(2*u) • v+u^2 • w

theorem square_chart(hTwo:(2:K)≠0)(u:K)(y:W):
    mNeg (K:=K) (1,u,y) (1,u,y)=(1,-u,stepW u y):=by
  apply Prod.ext
  · norm_num [mNeg,m,product]
  · apply Prod.ext
    · change eps (-1:K) * (1*u+1*u)=-u
      unfold eps
      field_simp [hTwo] <;> ring
    · funext i;fin_cases i <;>
      simp [mNeg,m,product,stepW,T,eps,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;>
      field_simp [hTwo] <;> ring

def Cfun(u:K)(y:W):W:=
    (4:K) • J y+(4:K) • J (J y)+(4*u) • (J (A y)-A (J y))-
      (4*u^2) • A (A y)
def C(u:K):W→ₗ[K]W where
  toFun:=Cfun u
  map_add' x y:=by
    funext i;fin_cases i <;> simp [Cfun,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  map_smul' c y:=by
    funext i;fin_cases i <;> simp [Cfun,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def d(u:K):W:=
    u • ((-4:K) • v-(4:K) • J v)+
      u^2 • ((4:K) • A v-(2:K) • J w)+(2*u^3) • A w

theorem step_two(u:K)(y:W):stepW (-u) (stepW u y)=y+C u y+d u:=by
  funext i;fin_cases i <;>
    simp [stepW,C,Cfun,d,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem square_two(hTwo:(2:K)≠0)(u:K)(y:W):
    mNeg (K:=K) (mNeg (K:=K) (1,u,y) (1,u,y)) (mNeg (K:=K) (1,u,y) (1,u,y))=
      (1,u,y+C u y+d u):=by
  rw [square_chart hTwo u y,square_chart hTwo (-u) _,step_two,neg_neg]

def C2(u:K)(y:W):W:=
    (16:K) • J (J y)+(16*u) • (J (J (A y))-A (J (J y)))-
      (16*u^2) • (J (A (A y))+A (A (J y)))

theorem C_square(u:K)(y:W):C u (C u y)=C2 u y:=by
  funext i;fin_cases i <;>
    simp [C,Cfun,C2,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem C_cubed_reduced(u:K)(y:W):C u (C2 u y)=0:=by
  funext i;fin_cases i <;>
    simp [C,Cfun,C2,J,A,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring

theorem C_cubed(u:K)(y:W):C u (C u (C u y))=0:=by rw [C_square u y,C_cubed_reduced]

def Hvec:W:=![1,3,3,0,3,0,0,0,0,0,0,0]
theorem C_square_d(u:K):C u (C u (d u))=(-64*u^3) • Hvec:=by
  rw [C_square]
  funext i;fin_cases i <;>
    simp [C2,d,Hvec,J,A,v,w,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

#print axioms square_chart
#print axioms square_two
#print axioms C_cubed
#print axioms C_square_d
end P10PeriodTwo
