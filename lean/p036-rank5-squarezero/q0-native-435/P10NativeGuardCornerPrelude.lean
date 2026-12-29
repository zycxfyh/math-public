import P10NativeGuardFormalValues

/-! UNCOMPILED original monogenic P(D_t)^2 bridge, using exactly the
previous formal ring and actual-chart lemmas. No auxiliary AC algebra,
matrix determinant, old compiled 4.38 object or finite-field function
identity. This first module obtains the square on the W corner. -/
noncomputable section
namespace P10NativeGuardCornerPencil
open Polynomial P10NativeFormalCancellation P10NativeFormalPencil
open P10NativeGuardFormalChart P10NativeGuardPolyValues P10NativeGuardFormalValues
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance RankFiveQ1DoubleWord
open P10NativeGuardRepeatedEps
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
local notation "B"=>Module.End K (K×W)
local notation "J" => (C (diagonal (1:E)):B[X])

def trueSeedV(T A:E)(v w:W)(ε:K):W:=
  (2:K) • T v-v+(T w+(ε-1) • w)+(2:K) • A v+A w
def trueSeedW(A:E)(v w:W)(ε:K):W:=
  (2*ε-1)^2 • w+(4*(2*ε-1)) • A v+(2*(2*ε-1)) • A w

@[simp] theorem atOne_smul(c:K)(p:B[X]):atOne (c • p)=c • atOne p:=by
  rw [smul_polynomial_C,map_mul,atOne_C,Algebra.smul_def]

@[simp] theorem corner_idem:J*J=J:=by
  rw [←Polynomial.C_mul,corner_diag]

theorem corner_Cdiag(A:E):J*C (diagonal A)=C (diagonal A):=by
  rw [←Polynomial.C_mul,corner_diag]
theorem Cdiag_corner(A:E):C (diagonal A)*J=C (diagonal A):=by
  rw [←Polynomial.C_mul,diag_corner]
theorem corner_Ccol(v:W):J*C (column (K:=K) v)=C (column (K:=K) v):=by
  rw [←Polynomial.C_mul,diagonal_column,Module.End.one_apply]

theorem corner_D(T A:E):
    J*pencil (diagonal T) (diagonal A)=pencil (diagonal T) (diagonal A) ∧
    pencil (diagonal T) (diagonal A)*J=pencil (diagonal T) (diagonal A):=by
  constructor
  · simp [pencil,mul_add,←mul_assoc,corner_Cdiag]
  · unfold pencil
    rw [add_mul,Cdiag_corner,mul_assoc,show X*J=J*X from Polynomial.X_mul,←mul_assoc,Cdiag_corner]

theorem corner_hcol(v w:W):J*hcol (K:=K) (column (K:=K) v) (column (K:=K) w)=hcol (K:=K) (column (K:=K) v) (column (K:=K) w):=by
  unfold hcol
  rw [mul_add,mul_smul_comm,←mul_assoc J (C (column (K:=K) v)),corner_Ccol,
    ←mul_assoc J (C (column (K:=K) w)),corner_Ccol]

theorem corner_vcol(T A:E)(v w:W)(ε:K):
    J*defcol (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε=
      defcol (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε:=by
  let D:B[X]:=pencil (diagonal T) (diagonal A)
  let H:B[X]:=hcol (K:=K) (column (K:=K) v) (column (K:=K) w)
  let k:B[X]:=C (column (K:=K) v)+C (column (K:=K) w)*X
  have hJD:J*D=D:=(corner_D T A).1
  have hJH:J*H=H:=corner_hcol v w
  have hJk:J*k=k:=by
    change J*(C (column (K:=K) v)+C (column (K:=K) w)*X)=_
    rw [mul_add,corner_Ccol,←mul_assoc,corner_Ccol]
  have hm:(D-ε • (1:B[X]))*H=D*H-ε • H:=by
    calc
      _=D*H-(ε • (1:B[X]))*H:=sub_mul D (ε • (1:B[X])) H
      _=_:=by rw [smul_mul_assoc,one_mul]
  have hDH:J*(D*H)=D*H:=by rw [←mul_assoc J D H,hJD]
  have hEH:J*(ε • H)=ε • H:=by rw [mul_smul_comm,hJH]
  have ht:J*((D-ε • 1)*H)=(D-ε • 1)*H:=by
    calc
      _=J*(D*H-ε • H):=congrArg (fun z:B[X]=>J*z) hm
      _=J*(D*H)-J*(ε • H):=mul_sub J (D*H) (ε • H)
      _=_:=by rw [hDH,hEH,←hm]
  change J*((D-ε • 1)*H+(2*ε-1) • (k*X))=_
  rw [mul_add,ht,mul_smul_comm,←mul_assoc J k X,hJk]
  rfl

theorem corner_wcol(A:E)(v w:W)(ε:K):
    J*wwcol (diagonal A) (column (K:=K) v) (column (K:=K) w) ε=
      wwcol (diagonal A) (column (K:=K) v) (column (K:=K) w) ε:=by
  unfold wwcol
  simp [mul_add,mul_smul_comm,←mul_assoc,corner_Ccol,corner_Cdiag]

/-- P and C0 are scalar-coefficient polynomial functions of D;
their commutation holds in the native noncommutative polynomial ring. -/
theorem commute_quad_cross(D:B[X])(p1 p0 ε:K):
    Commute (D^2+p1 • D+p0 • 1) ((D-ε • 1)*((2:K) • D-1)):=by
  let p:K[X]:=X^2+C p1*X+C p0
  let c:K[X]:=(X-C ε)*(C 2*X-1)
  have hp:aeval D p=D^2+p1 • D+p0 • 1:=by
    simp [p,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc]
  have hc:aeval D c=(D-ε • 1)*((2:K) • D-1):=by
    simp [c,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc]
  rw [←hp,←hc]
  change aeval D p*aeval D c=aeval D c*aeval D p
  rw [←map_mul,←map_mul,mul_comm p c]

theorem one_defcol(T A:E)(v w:W)(ε:K):
    atOne (defcol (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε)=
      column (K:=K) (trueSeedV T A v w ε):=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [defcol,pencil,hcol,trueSeedV,map_add,map_mul,map_pow,map_sub,atOne_smul,
    atOne_C,atOne_X,column,diagonal,Module.End.mul_apply,Module.End.one_apply,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,
    map_smul,smul_add,smul_sub,smul_smul] <;> first | (ring; done) | module

theorem one_wwcol(A:E)(v w:W)(ε:K):
    atOne (wwcol (diagonal A) (column (K:=K) v) (column (K:=K) w) ε)=column (K:=K) (trueSeedW A v w ε):=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [wwcol,hcol,trueSeedW,map_add,map_mul,map_pow,atOne_smul,atOne_C,atOne_X,
    column,diagonal,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,smul_add,smul_smul] <;> first | (ring; done) | module

/-- The corner image of a word agrees with the ordinary product of
corner letters on every polynomial vector already in that corner. -/
theorem diag_word_on(A T:E)(Z:B[X])(hJZ:J*Z=Z):
    ∀l:List Bool,C (diagonal (word A T l))*Z=
      C (word (diagonal A) (diagonal T) l)*Z:=by
  intro l
  induction l with
  | nil=>simpa [word] using hJZ
  | cons b l ih=>
    cases b <;> simp [word,letter,diag_mul,map_mul,mul_assoc,ih]

#print axioms corner_vcol
#print axioms commute_quad_cross
#print axioms one_defcol
#print axioms one_wwcol
#print axioms diag_word_on
end P10NativeGuardCornerPencil
