import P10NativeFormalPencil
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! UNCOMPILED. Formal chart formulas, generic over any noncommutative
K-algebra (instantiate the native operator/column ring). The key
derivative identity is a direct product rule, not pointwise
differentiation over K. -/
noncomputable section
namespace P10NativeGuardFormalChart
open Polynomial
open scoped Polynomial
variable {K R:Type*}[Field K][Ring R][Algebra K R]

def pencil(T A:R):R[X]:=C T+C A*X
def hcol(v w:R):R[X]:=(2:K) • (C v*X)+C w*X^2
def defcol(T A v w:R)(e:K):R[X]:=
  (pencil T A-e • 1)*hcol (K:=K) v w+(2*e-1) • ((C v+C w*X)*X)
def wwcol(A v w:R)(e:K):R[X]:=
  (2*e-1)^2 • (C w*X^2)+(2*(2*e-1)) • (C A*hcol (K:=K) v w*X)
def opcol(T A:R)(e:K):R[X]:=
  (2*e-1) • (C A*X)+(pencil T A-e • 1)*((2:K) • pencil T A-1)
def qpoly(T A:R)(p1 p0:K):R[X]:=
  (pencil T A)^2+p1 • pencil T A+p0 • 1

/-- P'(X) for the quadratic noncommutative pencil: both orders
D A and A D appear. -/
theorem derivative_qpoly(T A:R)(p1 p0:K):
    derivative (qpoly T A p1 p0)=C A*pencil T A+pencil T A*C A+p1 • C A:=by
  have h:derivative (pencil T A)=C A:=by simp [pencil,derivative_mul]
  rw [qpoly,pow_two,derivative_add,derivative_add,derivative_mul,
    derivative_smul,derivative_smul,derivative_one,smul_zero,h,add_zero]

/-- Exact formal derivative of the defect column along p+tn. -/
theorem derivative_defcol(T A v w:R)(e:K):
    derivative (defcol T A v w e)=
      C A*hcol (K:=K) v w+(pencil T A-e • 1)*((2:K) • C v+(2:K) • (C w*X))+
      (2*e-1) • (C v+(2:K) • (C w*X)):=by
  have hd:derivative (pencil T A)=C A:=by simp [pencil,derivative_mul]
  have hh:derivative (hcol (K:=K) v w)=
      (2:K) • C v+(2:K) • (C w*X):=by
    have hx:derivative (X^2:R[X])=X+X:=by simp [pow_two,derivative_mul]
    rw [hcol,derivative_add,derivative_smul,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,mul_one,
      derivative_mul,derivative_C,zero_mul,zero_add,hx,mul_add]
    simp only [two_smul]
  rw [defcol,derivative_add,derivative_mul,derivative_sub,hd,derivative_smul,derivative_one,
    smul_zero,sub_zero,hh,derivative_smul,derivative_mul,derivative_add,derivative_C,
    derivative_mul,derivative_C,derivative_X]
  simp [zero_mul,mul_one,zero_add,mul_assoc,smul_add] <;> module

/-- Bilinear chart identity:
w_t+(2D_t−1)v_t=d t v_t'+J_t h_t.
It is exactly the derivative formula along x_t+s g_t, but expressed
using only the ordinary native *formal* polynomial derivative. -/
theorem actual_formal_defect_derivative(T A v w:R)(e:K):
    wwcol A v w e+((2:K) • pencil T A-1)*defcol T A v w e=
      (2*e-1) • (derivative (defcol T A v w e)*X)+opcol T A e*hcol (K:=K) v w:=by
  rw [derivative_defcol]
  let D:R[X]:=pencil T A
  let H:R[X]:=hcol (K:=K) v w
  let B:R[X]:=C w*X
  let k:R[X]:=C v+B
  let d:K:=2*e-1
  let M:R[X]:=D-e • 1
  let J:R[X]:=(2:K) • D-1
  have hB:C w*X^2=B*X:=by rw [pow_two,←mul_assoc]
  have hk:(2:K) • C v+(2:K) • (C w*X)=(2:K) • k:=by change _=(2:K) • (C v+C w*X);rw [smul_add]
  have hkB:C v+(2:K) • (C w*X)=k+B:=by change _=(C v+C w*X)+C w*X;rw [two_smul];abel
  have hJM:J*M=M*J:=by
    dsimp only [J,M]
    simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_smul]
    module
  have hJ:J=(2:K) • M+d • (1:R[X]):=by
    dsimp only [J,M,d]
    simp only [smul_sub,smul_smul,sub_smul]
    module
  have hJk:J*(k*X)=(2:K) • (M*(k*X))+d • (k*X):=by
    rw [hJ,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
  have hCA:C A*X*H=C A*H*X:=by
    rw [mul_assoc (C A) X H,show X*H=H*X from Polynomial.X_mul,←mul_assoc]
  have hLeft:J*(M*H+d • (k*X))=M*J*H+d • ((2:K) • (M*(k*X))+d • (k*X)):=by
    rw [mul_add,mul_smul_comm,←mul_assoc J M H,hJM,hJk]
  have hRight:(d • (C A*X)+M*J)*H=d • (C A*H*X)+M*J*H:=by
    rw [add_mul,smul_mul_assoc,hCA]
  change d^2 • (C w*X^2)+(2*d) • (C A*H*X)+J*(M*H+d • (k*X))=
    d • ((C A*H+M*((2:K) • C v+(2:K) • (C w*X))+d • (C v+(2:K) • (C w*X)))*X)+
      (d • (C A*X)+M*J)*H
  rw [hB,hk,hLeft,hRight,hkB]
  simp only [add_mul,mul_smul_comm,smul_mul_assoc,smul_add,smul_smul,mul_assoc]
  module

/-- Formal kernel derivative step on the W corner. The actual operator
identity is only needed on the defect column H, not outside W. -/
theorem seed_derivative_corner(P D J G V W H:R[X])
    (hPV:P*V=0)(hPJH:P*J*H=0)
    (hPD:P*D=D*P)(hPG:P*G=G*P)
    (hDer:W+(2*D-1)*V=G*derivative V+J*H):
    P*W=-(G*(derivative P*V)):=by
  have hv:=congrArg derivative hPV
  rw [derivative_mul,derivative_zero] at hv
  have h2:P*((2*D-1)*V)=0:=by
    have he:P*(2*D-1)=(2*D-1)*P:=by
      simp only [two_mul,mul_sub,sub_mul,mul_add,add_mul,hPD,mul_one,one_mul]
    rw [←mul_assoc,he,mul_assoc,hPV,mul_zero]
  have hh:=congrArg (fun z:R[X]=>P*z) hDer
  rw [mul_add,h2,add_zero,mul_add,←mul_assoc P G,hPG,mul_assoc G P,
    ←mul_assoc P J,hPJH,add_zero] at hh
  have hz:P*derivative V=-(derivative P*V):=by
    calc
      _=-(derivative P*V)+(derivative P*V+P*derivative V):=by abel
      _=-(derivative P*V):=by rw [hv,add_zero]
  rw [hh,hz,mul_neg]

#print axioms derivative_qpoly
#print axioms derivative_defcol
#print axioms actual_formal_defect_derivative
#print axioms seed_derivative_corner
end P10NativeGuardFormalChart
