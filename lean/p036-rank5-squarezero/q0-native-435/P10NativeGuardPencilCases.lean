import P10NativeGuardScalarPolys

/-! UNCOMPILED central polynomial manipulation for the actual
case decomposition. No arbitrary squarefree spectrum assumption:
no-cross tails are handled by scalar Bezout; a crossing root forces
a split quadratic already over K. -/
noncomputable section
namespace P10NativeGuardPencilCases
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardScalarPolys P10NativeGuardPencilTransport P10NativeGuardFormalValues
open P10NativeGuardRepeatedEps RankFiveQ1IdempotentSourceQuartic
open scoped Polynomial
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

def crossAt(D:E[X])(ε:K):E[X]:=(D-ε • 1)*((2:K) • D-1)

theorem tail_aeval(D:E[X])(p1 p0:K):
    aeval D (tail p1 p0)=D^2+p1 • D+p0 • 1:=by
  simp [tail,Polynomial.aeval_C,Polynomial.aeval_X,Algebra.algebraMap_eq_smul_one,smul_mul_assoc]
theorem crossing_aeval(D:E[X])(ε:K):
    aeval D (crossing ε)=crossAt D ε:=by
  simp [crossing,crossAt,Polynomial.aeval_C,Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc]

theorem cross_commutes(T A:E)(ε p1 p0:K):
    Commute (qpoly T A p1 p0) (crossAt (pencil T A) ε):=by
  rw [←crossing_aeval,show qpoly T A p1 p0=aeval (pencil T A) (tail p1 p0) by
    rw [tail_aeval];rfl]
  exact evaluated_commute _ _ _

/-- X is central; iterating an identity PA X=GP needs no
commutation between A and G. -/
theorem iterate_X(P a G:E[X])(h:P*a*X=G*P):
    ∀k:Nat,P*a^k*X^k=G^k*P:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
    have hc:a*X^k=X^k*a:=Polynomial.X_pow_mul.symm
    calc
      _=P*a^k*a*X^k*X:=by simp [pow_succ,mul_assoc]
      _=(P*a^k*X^k)*a*X:=by
        rw [mul_assoc (P*a^k) a, hc,←mul_assoc]
      _=G^(k+1)*P:=by rw [ih,mul_assoc (G^k) P a,mul_assoc,h,←mul_assoc,pow_succ]

/-- Formal F1 yields P C (D)^4=0 from the already actual A^4=0.
No division by t itself; all uses of X are coefficient shifts. -/
theorem cross_four(T A:E)(ε p1 p0:K)(hd:2*ε-1≠0)(hA4:A^4=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0):
    qpoly T A p1 p0*(crossAt (pencil T A) ε)^4=0:=by
  let P:=qpoly T A p1 p0
  let Q:=crossAt (pencil T A) ε
  let d:=2*ε-1
  let G:=(-d⁻¹) • Q
  have hOp:opcol T A ε=d • (C A*X)+Q:=rfl
  rw [hOp,mul_add,mul_smul_comm,←mul_assoc] at hF
  have hd':d≠0:=hd
  have hA:P*C A*X=G*P:=by
    have he:P*C A*X=(-d⁻¹) • (P*Q):=
      P10NativeGuardCornerPencil.scalar_cancel_sum (R:=E[X]) d hd' (P*C A*X) (P*Q) hF
    have hec:P*Q=Q*P:=(cross_commutes T A ε p1 p0).eq
    rw [he,hec]
    change _=((-d⁻¹) • Q)*P
    rw [smul_mul_assoc]
  have h4:=iterate_X P (C A) G hA 4
  rw [←map_pow,hA4,map_zero,mul_zero,zero_mul] at h4
  have hG:G^4=(-d⁻¹)^4 • Q^4:=by
    dsimp [G]
    simp only [pow_succ,pow_zero,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,mul_assoc]
  rw [hG,smul_mul_assoc] at h4
  have hz:Q^4*P=0:=cancel_scalar _ (pow_ne_zero 4 (neg_ne_zero.mpr (inv_ne_zero hd'))) _ h4.symm
  exact (cross_commutes T A ε p1 p0).pow_right 4 |>.eq.trans hz

/-- No-cross case: the entire formal quadratic pencil vanishes. -/
theorem no_cross_P(T A:E)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hd:2*ε-1≠0)
    (he:pval p1 p0 ε≠0)(hh:pval p1 p0 (1/2)≠0)
    (hP:(qpoly T A p1 p0)^2=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0):
    qpoly T A p1 p0=0:=by
  have hA4: A^4=0:=(P2_coefficients T A p1 p0 hP).2.2.2.2
  have h4:=cross_four T A ε p1 p0 hd hA4 hF
  have h:=no_cross_ann (pencil T A) (tail p1 p0) (crossing ε)
    (cross_coprime p1 p0 ε hTwo he hh) (by simpa [tail_aeval,qpoly] using hP)
    (by simpa [tail_aeval,crossing_aeval,qpoly] using h4)
  simpa [tail_aeval,qpoly] using h

/-- Pure no-cross word implication: A²=0 and AT=−TA−p1 A. -/
theorem zero_P_gaps(T A:E)(p1 p0:K)(w:W)(h:qpoly T A p1 p0=0):
    (∀i j:Nat,A*T^i*A*T^j*A=0)∧(∀i j:Nat,(A*T^i*A*T^j) w=0):=by
  have hA2:A^2=0:=by
    have hh:=congrArg (fun q:E[X]=>q.coeff 2) h
    simpa [qpoly_coeff2] using hh
  have hC1:T*A+A*T+p1 • A=0:=by
    have hh:=congrArg (fun q:E[X]=>q.coeff 1) h
    simpa [qpoly_coeff1] using hh
  have hAT:A*T=-(T*A)-p1 • A:=by linear_combination (norm:=module) hC1
  have hPair:∀i:Nat,A*T^i*A=0:=by
    intro i
    induction i with
    | zero=>simpa [pow_two] using hA2
    | succ i ih=>
      calc
        _=(A*T)*T^i*A:=by rw [pow_succ',←mul_assoc]
        _=0:=by rw [hAT];simp [sub_mul,neg_mul,smul_mul_assoc,mul_assoc,ih]
  constructor
  · intro i j;rw [hPair,zero_mul,zero_mul]
  · intro i j;rw [hPair,zero_mul,LinearMap.zero_apply]

/-- Distinct-root case: P(D_t) A=0 as a formal identity, without a
basis in W. The only factor division is over the explicit scalar
polynomial in K[X]. -/
theorem distinct_formal_PA(T A:E)(ε p1 p0 r s:K)(hd:2*ε-1≠0)(hrs:r≠s)
    (hTail:tail p1 p0=(X-C r)*(X-C s))
    (hP:(qpoly T A p1 p0)^2=0)
    (hF:qpoly T A p1 p0*opcol T A ε=0):
    qpoly T A p1 p0*C A=0:=by
  have hA4: A^4=0:=(P2_coefficients T A p1 p0 hP).2.2.2.2
  have h4:=cross_four T A ε p1 p0 hd hA4 hF
  have h1:aeval (pencil T A) ((X-C r)*(X-C s))=qpoly T A p1 p0:=by
    rw [←hTail,tail_aeval];rfl
  have hpc:=distinct_cross_ann (pencil T A) r s hrs (crossing ε)
    (by rw [h1];exact hP) (by rw [h1,crossing_aeval];exact h4)
  rw [h1,crossing_aeval] at hpc
  have hOp:opcol T A ε=(2*ε-1) • (C A*X)+crossAt (pencil T A) ε:=rfl
  rw [hOp,mul_add,mul_smul_comm,←mul_assoc,hpc,add_zero] at hF
  exact cancel_X _ (cancel_scalar _ hd _ hF)

theorem distinct_PA_coeffs(T A:E)(p1 p0:K)(h:qpoly T A p1 p0*C A=0):
    quad T p1 p0*A=0∧(T*A+A*T+p1 • A)*A=0∧A^3=0:=by
  have h0:=congrArg (fun p:E[X]=>p.coeff 0) h
  have h1:=congrArg (fun p:E[X]=>p.coeff 1) h
  have h2:=congrArg (fun p:E[X]=>p.coeff 2) h
  exact ⟨by simpa [Polynomial.coeff_mul_C,qpoly_coeff0,quad] using h0,
    by simpa [Polynomial.coeff_mul_C,qpoly_coeff1] using h1,
    by simpa [Polynomial.coeff_mul_C,qpoly_coeff2,pow_succ] using h2⟩

#print axioms cross_four
#print axioms no_cross_P
#print axioms zero_P_gaps
#print axioms distinct_formal_PA
end P10NativeGuardPencilCases
