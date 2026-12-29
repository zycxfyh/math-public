import P10LargeValues
import P10NativeGuardCornerPencil
import P10NativeGuardPencilTransport

/-! New characteristic-independent wrappers: use arbitrary five-point interpolation and exact prior algebraic proof declarations. Original accepted sources/objects remain unchanged. -/
noncomputable section
set_option maxHeartbeats 1500000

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

theorem square_corner_five(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0)
    (hGen:Generated A T (trueSeedV T A v w ε) (trueSeedW A v w ε)):
    (qpoly (diagonal T) (diagonal A) p1 p0)^2*J=0:=by
  let d:K:=2*ε-1
  let a:B[X]:=C (diagonal A)
  let t:B[X]:=C (diagonal T)
  let D:B[X]:=pencil (diagonal T) (diagonal A)
  let P:B[X]:=qpoly (diagonal T) (diagonal A) p1 p0
  let C0:B[X]:=(D-ε • 1)*((2:K) • D-1)
  let O:B[X]:=opcol (diagonal T) (diagonal A) ε
  let H:B[X]:=hcol (K:=K) (column (K:=K) v) (column (K:=K) w)
  let V:B[X]:=defcol (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε
  let Z:B[X]:=wwcol (diagonal A) (column (K:=K) v) (column (K:=K) w) ε
  let G:B[X]:=(-d⁻¹) • (C0*J)
  let M:B[X]:=d • (X:B[X])
  let k:B[X]:=p1 • (1:B[X])
  have hD:D=t+a*X:=rfl
  have hPD:P*D=D*P:=by
    dsimp [P,qpoly,D]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,pow_two]
    noncomm_ring
  have hPj:P*J=J*P:=by
    have hD1:= (corner_D T A).1
    have hD2:= (corner_D T A).2
    dsimp [P,qpoly]
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,pow_two]
    rw [mul_assoc, hD2, ←mul_assoc J, hD1]
  have hPC0:P*C0=C0*P:= (commute_quad_cross D p1 p0 ε).eq
  have hPG:P*G=G*P:=by
    dsimp [G]
    rw [mul_smul_comm,smul_mul_assoc,←mul_assoc,hPC0,mul_assoc,hPj,←mul_assoc]
  have hPM:P*M=M*P:=by
    dsimp [M]
    rw [mul_smul_comm,smul_mul_assoc,Polynomial.X_mul]
  have hPk:P*k=k*P:=by simp [k,mul_smul_comm,smul_mul_assoc]
  have hF1:P*O*J=0:=actual_formal_F1_five T A ε p1 p0 hTwo hFive hOp
  have hPV:P*V=0:=actual_formal_seedV_five T A v w ε p1 p0 hTwo hFive hA3 hSource
  have hJH:J*H=H:=corner_hcol v w
  have hJV:J*V=V:=corner_vcol T A v w ε
  have hJZ:J*Z=Z:=corner_wcol A v w ε
  have hPJH:P*O*H=0:=by
    rw [←hJH,←mul_assoc,hF1,zero_mul]
  have hA:P*a*X=G*P:=by
    have hO:O=d • (a*X)+C0:=rfl
    have haJ0:a*J=a:=Cdiag_corner A
    have haJ:(a*X)*J=a*X:=by
      rw [mul_assoc a X J,show X*J=J*X from Polynomial.X_mul,←mul_assoc a J X,haJ0]
    have hPAJ:P*(a*X)*J=P*a*X:=by rw [mul_assoc P (a*X) J,haJ,←mul_assoc P a X]
    rw [hO,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hPAJ] at hF1
    have he:P*a*X=(-d⁻¹) • (P*C0*J):=
      scalar_cancel_sum (R:=B[X]) d hd (P*a*X) (P*C0*J) hF1
    have hf:P*C0*J=(C0*J)*P:=by rw [hPC0,mul_assoc,hPj,←mul_assoc]
    rw [he,hf]
    change _=((-d⁻¹) • (C0*J))*P
    rw [smul_mul_assoc]
  have hDer:Z+(2*D-1)*V=M*derivative V+O*H:=by
    have hh:=actual_formal_defect_derivative (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε
    dsimp [Z,D,V,M,O,H,d]
    rw [smul_mul_assoc,Polynomial.X_mul]
    simpa [two_smul,two_mul] using hh
  have hPW:P*Z=-(M*(derivative P*V)):=
    seed_derivative_corner P D O M V Z H hPV hPJH hPD hPM hDer
  have hpder:derivative P=D*a+a*D+k*a:=by
    have hh:=derivative_qpoly (diagonal T) (diagonal A) p1 p0
    dsimp [P,D,a,k]
    simpa [smul_mul_assoc,add_comm,add_left_comm,add_assoc] using hh
  obtain ⟨hP2V,hP2Z⟩:=seed_square P D a t G k M V Z hA hPD hD hPk hPM hpder hPV hPW
  obtain ⟨hA2,hD2⟩:=square_invariant P D G (diagonal A) (diagonal T) hA
    (by simpa [hD] using hPD) hPG
  have hVwords:=formal_words (P^2) G V (diagonal A) (diagonal T) hA2 hD2 hP2V
  have hZwords:=formal_words (P^2) G Z (diagonal A) (diagonal T) hA2 hD2 hP2Z
  let F:=P^2*J
  have hVkill:∀l:List Bool,F*(C (diagonal (word A T l))*V)=0:=by
    intro l
    dsimp [F]
    rw [mul_assoc (P^2),←mul_assoc J,corner_Cdiag,diag_word_on A T V hJV]
    exact hVwords l
  have hZkill:∀l:List Bool,F*(C (diagonal (word A T l))*Z)=0:=by
    intro l
    dsimp [F]
    rw [mul_assoc (P^2),←mul_assoc J,corner_Cdiag,diag_word_on A T Z hJZ]
    exact hZwords l
  have hFCorner:F=F*J:=by dsimp [F];rw [mul_assoc,corner_idem]
  exact shifted_corner_assembly A T _ _ hGen F V Z hVkill hZkill
    (one_defcol T A v w ε) (one_wwcol A v w ε) hFCorner
#print axioms square_corner_five
end P10NativeGuardCornerPencil

namespace P10NativeGuardPencilTransport
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardFormalValues P10NativeGuardPolyValues P10NativeGuardCornerPencil
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R][AddCommGroup W][Module K W]
local notation "E" => Module.End K W
local notation "B" => Module.End K (K×W)

theorem actual_formal_P2_five(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0)
    (hGen:Generated A T (trueSeedV T A v w ε) (trueSeedW A v w ε)):
    (qpoly T A p1 p0)^2=0:=by
  have hh:=square_corner_five T A v w ε p1 p0 hTwo hFive hd hA3 hOp hSource hGen
  apply Polynomial.ext
  intro n
  apply diag_inj (K:=K) (W:=W)
  rw [Polynomial.coeff_zero,diag_zero,←square_coeff_corner T A p1 p0 n,hh,
    Polynomial.coeff_zero]
#print axioms actual_formal_P2_five
end P10NativeGuardPencilTransport

namespace P10NativeGuardPencilTransport
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardFormalValues P10NativeGuardPolyValues P10NativeGuardCornerPencil
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R][AddCommGroup W][Module K W]
local notation "E" => Module.End K W
local notation "B" => Module.End K (K×W)

theorem actual_formal_operator_five(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    qpoly T A p1 p0*opcol T A ε=0:=by
  apply formal_zero_degree_four_five _ (ndmul _ _ 2 2 (qpoly_deg _ _ _ _) (opcol_deg _ _ _))
    hTwo hFive
  intro u
  have he:atScalar u (qpoly T A p1 p0*opcol T A ε)=opValue T A ε p1 p0 u:=by
    apply LinearMap.ext
    intro x
    simp [qpoly,opcol,pencil,opValue,quad,map_add,map_mul,map_pow,map_sub,
      atScalar_smul,atScalar_X,atScalar_C,Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply,Module.End.one_apply,pow_succ,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,map_smul,map_add,map_sub,
      smul_add,smul_sub,smul_smul] <;> module
  rw [he,h]
#print axioms actual_formal_operator_five
end P10NativeGuardPencilTransport
