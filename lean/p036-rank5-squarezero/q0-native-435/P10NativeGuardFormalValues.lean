import P10NativeGuardPolyValues
import P10NativeFormalCancellation
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! UNCOMPILED bridge from exact actual-chart F1/F2 values to literal
formal polynomial identities in the existing block endomorphism
algebra. The W corner makes the full identity meaningful even when
the scalar coordinate of P(D) is nonzero. -/
noncomputable section
namespace P10NativeGuardFormalValues
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart P10NativeGuardPolyValues
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R]
  [AddCommGroup W][Module K W]
local notation "E"=>Module.End K W
local notation "B"=>Module.End K (K×W)

theorem ndadd(p q:R[X])(n:Nat)(hp:p.natDegree≤n)(hq:q.natDegree≤n):
    (p+q).natDegree≤n:=natDegree_add_le_of_degree_le hp hq
theorem ndsub(p q:R[X])(n:Nat)(hp:p.natDegree≤n)(hq:q.natDegree≤n):
    (p-q).natDegree≤n:=by
  rw [sub_eq_add_neg]
  exact ndadd p (-q) n hp (by simpa using hq)
theorem ndmul(p q:R[X])(a b:Nat)(hp:p.natDegree≤a)(hq:q.natDegree≤b):
    (p*q).natDegree≤a+b:=natDegree_mul_le.trans (Nat.add_le_add hp hq)
theorem ndsmul(p:R[X])(c:K)(n:Nat)(hp:p.natDegree≤n):
    (c • p).natDegree≤n:=(natDegree_smul_le c p).trans hp

theorem pencil_deg(T A:R):(pencil T A).natDegree≤1:=by
  apply ndadd
  · simp
  · exact ndmul (C A) X 0 1 (by simp) (by simpa using natDegree_X_pow_le (R:=R) 1)

theorem qpoly_deg(T A:R)(p1 p0:K):(qpoly T A p1 p0).natDegree≤2:=by
  unfold qpoly
  apply ndadd
  · apply ndadd
    · rw [pow_two]
      exact ndmul _ _ 1 1 (pencil_deg T A) (pencil_deg T A)
    · exact ndsmul _ _ 2 ((pencil_deg T A).trans (by decide))
  · exact ndsmul (1:R[X]) p0 2 (by simp)

theorem opcol_deg(T A:R)(e:K):(opcol T A e).natDegree≤2:=by
  unfold opcol
  apply ndadd
  · exact ndsmul _ _ 2 ((ndmul (C A) X 0 1 (by simp) (by simpa using natDegree_X_pow_le (R:=R) 1)).trans (by decide))
  · exact ndmul _ _ 1 1
      (ndsub _ _ 1 (pencil_deg T A) (ndsmul (1:R[X]) e 1 (by simp)))
      (ndsub _ _ 1 (ndsmul _ _ 1 (pencil_deg T A)) (by simp))

def sourceInner(T A v w:R)(e:K):R[X]:=
  ((2:K) • pencil T A-1)*C v+((pencil T A+(e-1) • 1)*C w)*X

theorem sourceInner_deg(T A v w:R)(e:K):(sourceInner T A v w e).natDegree≤2:=by
  unfold sourceInner
  apply ndadd
  · exact (ndmul _ _ 1 0 (ndsub _ _ 1 (ndsmul _ _ 1 (pencil_deg T A)) (by simp)) (by simp)).trans (by decide)
  · apply ndmul _ _ 1 1
    · exact ndmul _ _ 1 0 (ndadd _ _ 1 (pencil_deg T A) (ndsmul (1:R[X]) _ 1 (by simp))) (by simp)
    · simpa using natDegree_X_pow_le (R:=R) 1

/-- The actual lower defect column is t times the source expression. -/
theorem defcol_source(T A v w:R)(e:K):
    defcol T A v w e=sourceInner T A v w e*X:=by
  unfold defcol hcol sourceInner
  simp only [pow_two,mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,
    mul_assoc,smul_add,smul_sub,smul_smul,one_mul,mul_one]
  module

/-- Explicit leading quadratic coefficient; no monicity claim in
an endomorphism ring with zero divisors. -/
theorem qpoly_coeff2(T A:R)(p1 p0:K):(qpoly T A p1 p0).coeff 2=A^2:=by
  have hp: (pencil T A).coeff 1=A:=by simp [pencil,coeff_C_mul_X]
  unfold qpoly
  rw [pow_two]
  have hprod:((pencil T A)*(pencil T A)).coeff 2=A*A:=by
    exact (Polynomial.coeff_mul_add_eq_of_natDegree_le (pencil_deg T A) (pencil_deg T A)).trans (by rw [hp])
  have hdeg:=pencil_deg T A
  have hp2:(pencil T A).coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by omega : (pencil T A).natDegree<2)
  simp only [Polynomial.coeff_add,Polynomial.coeff_smul,hprod,hp2,Polynomial.coeff_one]
  simp [pow_two]

theorem sourceInner_coeff2(T A v w:R)(e:K):
    (sourceInner T A v w e).coeff 2=A*w:=by
  unfold sourceInner
  rw [Polynomial.coeff_add]
  simp [Polynomial.coeff_mul_C,Polynomial.coeff_sub,Polynomial.coeff_smul,
    Polynomial.coeff_add,Polynomial.coeff_mul_X,pencil,coeff_C_mul_X,Polynomial.coeff_one]

/-- Existing map representation on K×W is multiplicative on the
W-corner and linear on every column. -/
@[simp] theorem diag_mul(A T:E):diagonal (A*T)=diagonal A*diagonal T:=by
  ext x <;> simp [diagonal,Module.End.mul_apply]
@[simp] theorem diag_add(A T:E):diagonal (A+T)=diagonal A+diagonal T:=by
  ext x <;> simp [diagonal,LinearMap.add_apply]
@[simp] theorem diag_smul(c:K)(A:E):diagonal (c • A)=c • diagonal A:=by
  ext x <;> simp [diagonal,LinearMap.smul_apply]
@[simp] theorem diag_sub(A T:E):diagonal (A-T)=diagonal A-diagonal T:=by
  ext x <;> simp [diagonal,LinearMap.sub_apply]
@[simp] theorem diag_zero:diagonal (0:E)=0:=by ext x <;> simp [diagonal]
@[simp] theorem col_add(v w:W):column (K:=K) (v+w)=column (K:=K) v+column (K:=K) w:=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [column,smul_add]
@[simp] theorem col_sub(v w:W):column (K:=K) (v-w)=column (K:=K) v-column (K:=K) w:=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [column,smul_sub]
@[simp] theorem col_smul(c:K)(v:W):column (K:=K) (c • v)=c • column (K:=K) v:=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [column,smul_smul,mul_comm]
@[simp] theorem col_zero:column (K:=K) (0:W)=0:=by apply LinearMap.ext;intro x;apply Prod.ext <;> simp [column,LinearMap.zero_apply]
@[simp] theorem diag_inj:Function.Injective (diagonal (K:=K) (W:=W)):=by
  intro A T h
  ext x
  have he:=congrArg (fun f:B=>(f (0,x)).2) h
  exact he

@[simp] theorem corner_diag(A:E):diagonal (1:E)*diagonal A=diagonal A:=by
  rw [←diag_mul,one_mul]
@[simp] theorem diag_corner(A:E):diagonal A*diagonal (1:E)=diagonal A:=by
  rw [←diag_mul,mul_one]

theorem corner_P_eval(T A:E)(ε p1 p0:K)(u:K):
    atScalar u (qpoly (diagonal T) (diagonal A) p1 p0*
      opcol (diagonal T) (diagonal A) ε*C (diagonal (1:E)))=
      diagonal (opValue T A ε p1 p0 u):=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [qpoly,opcol,pencil,opValue,quad,map_add,map_mul,map_pow,map_sub,atScalar_smul,
    atScalar_X,atScalar_C,Algebra.algebraMap_eq_smul_one,diagonal,
    Module.End.mul_apply,Module.End.one_apply,pow_succ,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,map_smul,map_add,map_sub,map_zero,
    smul_add,smul_sub,smul_smul] <;> first | (ring; done) | module

theorem source_eval(T A:E)(v w:W)(ε p1 p0:K)(u:K):
    atScalar u (qpoly (diagonal T) (diagonal A) p1 p0*
      sourceInner (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε)=
      column (K:=K) (sourceValue T A ε p1 p0 v w u):=by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [qpoly,sourceInner,pencil,sourceValue,quad,map_add,map_mul,map_pow,map_sub,
    atScalar_smul,atScalar_X,atScalar_C,Algebra.algebraMap_eq_smul_one,
    column,diagonal,Module.End.mul_apply,Module.End.one_apply,pow_succ,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_smul,
    map_add,map_sub,map_zero,smul_add,smul_sub,smul_smul] <;> first | (ring; done) | module

/-- The *actual* F1 formal corner identity. -/
theorem actual_formal_F1(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    qpoly (diagonal T) (diagonal A) p1 p0*
      opcol (diagonal T) (diagonal A) ε*C (diagonal (1:E))=0:=by
  have hdeg:(qpoly (diagonal T) (diagonal A) p1 p0*
      opcol (diagonal T) (diagonal A) ε*C (diagonal (1:E))).natDegree≤4:=by
    exact ndmul _ _ 4 0
      (ndmul _ _ 2 2 (qpoly_deg _ _ _ _) (opcol_deg _ _ _)) (by simp)
  apply formal_zero_degree_four _ hdeg hTwo hThree
  intro u;rw [corner_P_eval,h,diag_zero]

/-- Actual F2 as a formal polynomial; the t^4 coefficient is literally
the rank-implied A³w, not a discarded finite-field artifact. -/
theorem actual_formal_F2(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hA3:(A^3) w=0)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    qpoly (diagonal T) (diagonal A) p1 p0*
      sourceInner (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε=0:=by
  let Q:=qpoly (diagonal T) (diagonal A) p1 p0
  let Y:=sourceInner (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε
  change Q*Y=0
  have hQ:Q.natDegree≤2:=qpoly_deg _ _ _ _
  have hY:Y.natDegree≤2:=sourceInner_deg _ _ _ _ _
  have hde:(Q*Y).natDegree≤4:=ndmul _ _ 2 2 hQ hY
  have h4:(Q*Y).coeff 4=0:=by
    change (Q*Y).coeff (2+2)=0
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hQ hY,qpoly_coeff2,sourceInner_coeff2]
    have he:(diagonal A)^2*(diagonal A*column (K:=K) w)=column (K:=K) ((A^3) w):=by
      rw [pow_two,mul_assoc,diagonal_column,diagonal_column,diagonal_column]
      congr 1 <;> simp [pow_succ,Module.End.mul_apply]
    rw [he,hA3,col_zero]
  apply formal_zero_degree_three _ (degree_drop4 _ hde h4) hTwo hThree
  intro u hu
  dsimp [Q,Y]
  rw [source_eval,h _ hu,col_zero]

/-- Actual formal P v_t=0; the t factor is retained explicitly. -/
theorem actual_formal_seedV(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hA3:(A^3) w=0)
    (h:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0):
    qpoly (diagonal T) (diagonal A) p1 p0*
      defcol (diagonal T) (diagonal A) (column (K:=K) v) (column (K:=K) w) ε=0:=by
  rw [defcol_source,←mul_assoc,actual_formal_F2 _ _ _ _ _ _ _ hTwo hThree hA3 h,zero_mul]

#print axioms actual_formal_F1
#print axioms actual_formal_F2
#print axioms actual_formal_seedV
end P10NativeGuardFormalValues
