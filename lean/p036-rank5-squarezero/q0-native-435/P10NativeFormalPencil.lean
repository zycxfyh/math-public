import P10NativeFormalCancellation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NoncommRing

/-! UNCOMPILED formal P² cancellation chain. Uses only the pinned
native noncommutative polynomial ring and derivative *product rule*.
All actual p-chart identities are to be supplied by GuardCoefficients
and GuardGeneration, not asserted as original facts here. -/
noncomputable section
namespace P10NativeFormalPencil
open Polynomial P10NativeFormalCancellation RankFiveQ1DoubleWord
open scoped Polynomial
variable {R:Type*}[Ring R]

/-- The second action T is closed in the same kernel once D=T+XA is
commuting with F and A-stability has been established. -/
theorem stable_T(F T A G Z:R[X])
    (hA:F*A*X=G*F)
    (hD:F*(T+A*X)=(T+A*X)*F)(hz:F*Z=0):
    F*(T*Z)=0:=by
  have ha:=stable_formal F A G Z hA hz
  have h1:F*((T+A*X)*Z)=0:=by
    rw [←mul_assoc,hD,mul_assoc,hz,mul_zero]
  have h2:F*(A*X*Z)=0:=by
    calc
      _=F*(A*Z)*X:=by rw [mul_assoc A X Z,show X*Z=Z*X from Polynomial.X_mul,←mul_assoc A Z X,←mul_assoc]
      _=0:=by rw [ha,zero_mul]
  rw [add_mul,mul_add,h2,add_zero] at h1
  exact h1

theorem formal_words(F G Z:R[X])(A T:R)
    (hA:F*C A*X=G*F)
    (hD:F*(C T+C A*X)=(C T+C A*X)*F)(hz:F*Z=0):
    ∀l:List Bool,F*(C (word A T l)*Z)=0:=by
  intro l
  induction l with
  | nil=>simpa [word] using hz
  | cons b l ih=>
    cases b
    · simp only [word,letter,if_false,map_mul,mul_assoc]
      exact stable_T F (C T) (C A) G _ hA hD ih
    · simp only [word,letter,if_true,map_mul,mul_assoc]
      exact stable_formal F (C A) G _ hA ih

/-- Actual v_t derivative identity converts the known source relation
into P w_t=−dX P' v_t. This generic ring equality is the precise native
consumer of that (bilinearly derived) identity. -/
theorem seed_derivative(P D J G V W H:R[X])
    (hPV:P*V=0)(hPJ:P*J=0)
    (hPD:P*D=D*P)(hPG:P*G=G*P)
    (hDer:W+(2*D-1)*V=G*derivative V+J*H):
    P*W=-(G*(derivative P*V)):=by
  have hv:=congrArg derivative hPV
  rw [derivative_mul,derivative_zero] at hv
  have h2:P*((2*D-1)*V)=0:=by
    have he:P*(2*D-1)=(2*D-1)*P:=by
      simp only [two_mul,add_mul,mul_sub,sub_mul,mul_add,hPD,mul_one,one_mul]
    rw [←mul_assoc,he,mul_assoc,hPV,mul_zero]
  have hh:=congrArg (fun z:R[X]=>P*z) hDer
  rw [mul_add,h2,add_zero,mul_add,←mul_assoc P G,hPG,mul_assoc G P,
    ←mul_assoc P J,hPJ,zero_mul,add_zero] at hh
  have hz:P*derivative V=-(derivative P*V):=by
    calc
      _=-(derivative P*V)+(derivative P*V+P*derivative V):=by abel
      _=-(derivative P*V):=by rw [hv,add_zero]
  rw [hh,hz,mul_neg]

/-- If P annihilates V and the derivative is a quadratic-pencil
derivative, then P P' V=0 by invariance, so P² kills W too. -/
theorem seed_square(P D A T G k M V W:R[X])
    (hA:P*A*X=G*P)(hD:P*D=D*P)(hDT:D=T+A*X)
    (hk:P*k=k*P)(hM:P*M=M*P)
    (hPprime:derivative P=D*A+A*D+k*A)
    (hPV:P*V=0)(hPW:P*W=-(M*(derivative P*V))):
    P^2*V=0∧P^2*W=0:=by
  have hAV:=stable_formal P A G V hA hPV
  have hDV:P*(D*V)=0:=by rw [←mul_assoc,hD,mul_assoc,hPV,mul_zero]
  have hDAV:P*(D*(A*V))=0:=by rw [←mul_assoc,hD,mul_assoc,hAV,mul_zero]
  have hADV:=stable_formal P A G (D*V) hA hDV
  have hkAV:P*(k*(A*V))=0:=by rw [←mul_assoc,hk,mul_assoc,hAV,mul_zero]
  have hPprimeV:P*(derivative P*V)=0:=by
    rw [hPprime,add_mul,add_mul,mul_add,mul_add,mul_assoc D A V,mul_assoc A D V,mul_assoc k A V,
      hDAV,hADV,hkAV,zero_add,zero_add]
  constructor
  · rw [pow_two,mul_assoc,hPV,mul_zero]
  · rw [pow_two,mul_assoc,hPW,mul_neg,←mul_assoc P M,hM,mul_assoc M P,hPprimeV,mul_zero,neg_zero]

/-- P² inherits both kernel invariances once G is polynomial in D. -/
theorem square_invariant(P D G:R[X])(A T:R)
    (hA:P*C A*X=G*P)(hD:P*(C T+C A*X)=(C T+C A*X)*P)
    (hPG:P*G=G*P):
    P^2*C A*X=G*P^2∧
    P^2*(C T+C A*X)=(C T+C A*X)*P^2:=by
  constructor
  · calc
      _=P*(P*C A*X):=by noncomm_ring
      _=G*P^2:=by rw [hA,←mul_assoc,hPG,mul_assoc,pow_two]
  · calc
      _=P*(P*(C T+C A*X)):=by noncomm_ring
      _=(C T+C A*X)*P^2:=by rw [hD,←mul_assoc,hD,mul_assoc,pow_two]

/-- Evaluation at one is a ring hom for noncommutative coefficients
because one is central. -/
def atOne:R[X]→+*R:=Polynomial.eval₂RingHom' (RingHom.id R) 1 (fun a=>Commute.one_right _)
@[simp] theorem atOne_C(a:R):atOne (C a)=a:=by
  change Polynomial.eval₂ (RingHom.id R) 1 (C a)=a
  simp
@[simp] theorem atOne_X:atOne (X:R[X])=1:=by
  change Polynomial.eval₂ (RingHom.id R) 1 X=1
  simp

theorem coeff_shifted_zero(F:R[X]):(up F).coeff 0=atOne F:=by
  induction F using Polynomial.induction_on' with
  | add p q hp hq=>simp [map_add,hp,hq]
  | monomial n a=>
    rw [←Polynomial.C_mul_X_pow_eq_monomial]
    have hp:∀k:ℕ,((X+1:R[X])^k).coeff 0=1:=by
      intro k
      induction k with
      | zero=>simp
      | succ k ih=>simp [pow_succ,Polynomial.mul_coeff_zero,ih]
    simp [map_mul,map_pow,Polynomial.mul_coeff_zero,hp]

section Corner
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
local notation "B"=>Module.End K (K×W)

/-- Once formal P² annihilates all actual polynomial seed words, the
genuine mono condition makes every coefficient of the W-corner vanish.
The vectors V(1),W(1) are *actual* normalized seeds. -/
theorem shifted_corner_assembly(A T:E)(v w:W)(h:Generated A T v w)
    (F V Z:B[X])
    (hV:∀l:List Bool,F*(C (diagonal (word A T l))*V)=0)
    (hZ:∀l:List Bool,F*(C (diagonal (word A T l))*Z)=0)
    (hV1:atOne V=column v)(hZ1:atOne Z=column w)
    (hCorner:F=F*C (diagonal (1:E))):F=0:=by
  let ZV:List Bool→B[X]:=fun l=>up (C (diagonal (word A T l))*V)
  let ZZ:List Bool→B[X]:=fun l=>up (C (diagonal (word A T l))*Z)
  have hF:up F=0:=by
    apply formal_corner_zero A T v w h (up F) ZV ZZ
    · intro l
      dsimp [ZV]
      rw [←map_mul,hV,map_zero]
    · intro l
      dsimp [ZZ]
      rw [←map_mul,hZ,map_zero]
    · intro l
      dsimp [ZV]
      rw [coeff_shifted_zero,map_mul,atOne_C,hV1,diagonal_column]
    · intro l
      dsimp [ZZ]
      rw [coeff_shifted_zero,map_mul,atOne_C,hZ1,diagonal_column]
    · have hc:=congrArg up hCorner
      simpa [map_mul] using hc
  have hh:=congrArg down hF
  simpa [down_up,map_zero] using hh
end Corner

#print axioms stable_T
#print axioms formal_words
#print axioms seed_derivative
#print axioms seed_square
#print axioms shifted_corner_assembly
end P10NativeFormalPencil
