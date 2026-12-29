import P10NativeGuardCornerPencil

/-! UNCOMPILED. Restrict the physically exact formal W-corner identity
back to the endomorphism polynomial of W, coefficient by coefficient.
No custom polynomial ring or nonunital map framework. -/
noncomputable section
namespace P10NativeGuardPencilTransport
open Polynomial P10NativeFormalCancellation P10NativeGuardFormalChart
open P10NativeGuardFormalValues P10NativeGuardPolyValues P10NativeGuardCornerPencil
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open scoped Polynomial
variable {K R W:Type*}[Field K][Ring R][Algebra K R][AddCommGroup W][Module K W]
local notation "E" => Module.End K W
local notation "B" => Module.End K (K×W)

@[simp] theorem qpoly_coeff0(T A:R)(p1 p0:K):
    (qpoly T A p1 p0).coeff 0=T^2+p1 • T+p0 • 1:=by
  simp [qpoly,pencil,pow_two,Polynomial.mul_coeff_zero,Polynomial.coeff_smul]
@[simp] theorem qpoly_coeff1(T A:R)(p1 p0:K):
    (qpoly T A p1 p0).coeff 1=T*A+A*T+p1 • A:=by
  simp [qpoly,pencil,pow_two,Polynomial.mul_coeff_one,Polynomial.coeff_smul,
    Polynomial.coeff_C_mul_X,Polynomial.coeff_one]

theorem diag_coeff_corner(T A:E)(p1 p0:K)(n:Nat):
    (qpoly (diagonal T) (diagonal A) p1 p0).coeff n*diagonal (1:E)=
      diagonal ((qpoly T A p1 p0).coeff n):=by
  by_cases hn:n≤2
  · obtain rfl|rfl|rfl : n=0∨n=1∨n=2:=by omega
    · simp [qpoly_coeff0,pow_two,add_mul,smul_mul_assoc,←diag_mul,diag_corner]
    · simp [qpoly_coeff1,add_mul,smul_mul_assoc,←diag_mul,diag_corner]
    · simp [qpoly_coeff2,pow_two,←diag_mul,diag_corner]
  · rw [coeff_eq_zero_of_natDegree_lt ((qpoly_deg _ _ _ _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((qpoly_deg _ _ _ _).trans_lt (by omega)),
      zero_mul,diag_zero]

def diagLinear:E→ₗ[K]B where
  toFun:=diagonal
  map_add':=diag_add
  map_smul':=diag_smul

/-- The two convolution products agree on each coefficient of the W
corner. This supplies a native injective restriction using no
nonunital polynomial extension. -/
theorem square_coeff_corner(T A:E)(p1 p0:K)(n:Nat):
    ((qpoly (diagonal T) (diagonal A) p1 p0)^2*C (diagonal (1:E))).coeff n=
      diagonal (((qpoly T A p1 p0)^2).coeff n):=by
  let PB:=qpoly (diagonal T) (diagonal A) p1 p0
  let PW:=qpoly T A p1 p0
  change (PB^2*C (diagonal (1:E))).coeff n=diagonal ((PW^2).coeff n)
  rw [Polynomial.coeff_mul_C,pow_two,pow_two,Polynomial.coeff_mul,Polynomial.coeff_mul,
    Finset.sum_mul]
  change (∑ x∈Finset.antidiagonal n, PB.coeff x.1*PB.coeff x.2*diagonal (1:E))=
    diagLinear (∑ x∈Finset.antidiagonal n, PW.coeff x.1*PW.coeff x.2)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  change PB.coeff x.1*PB.coeff x.2*diagonal (1:E)=diagonal (PW.coeff x.1*PW.coeff x.2)
  have hi:PB.coeff x.1*diagonal (1:E)=diagonal (PW.coeff x.1):=diag_coeff_corner T A p1 p0 x.1
  have hj:PB.coeff x.2*diagonal (1:E)=diagonal (PW.coeff x.2):=diag_coeff_corner T A p1 p0 x.2
  calc
    _=PB.coeff x.1*(PB.coeff x.2*diagonal (1:E)):=mul_assoc _ _ _
    _=PB.coeff x.1*(diagonal (1:E)*diagonal (PW.coeff x.2)):=by rw [hj,corner_diag]
    _=(PB.coeff x.1*diagonal (1:E))*diagonal (PW.coeff x.2):= (mul_assoc _ _ _).symm
    _=_:=by rw [hi,diag_mul]

theorem actual_formal_P2(T A:E)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0)
    (hGen:Generated A T (trueSeedV T A v w ε) (trueSeedW A v w ε)):
    (qpoly T A p1 p0)^2=0:=by
  have hh:=square_corner T A v w ε p1 p0 hTwo hThree hd hA3 hOp hSource hGen
  apply Polynomial.ext
  intro n
  apply diag_inj (K:=K) (W:=W)
  rw [Polynomial.coeff_zero,diag_zero,←square_coeff_corner T A p1 p0 n,hh,
    Polynomial.coeff_zero]

/-- Direct actual F1 on W itself, independently using the exact five
evaluation points. The block version was required only for the vector
formal P² argument. -/
theorem actual_formal_operator(T A:E)(ε p1 p0:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (h:∀u:K,opValue T A ε p1 p0 u=0):
    qpoly T A p1 p0*opcol T A ε=0:=by
  apply formal_zero_degree_four _ (ndmul _ _ 2 2 (qpoly_deg _ _ _ _) (opcol_deg _ _ _))
    hTwo hThree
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

/-- All five concrete square-pencil coefficients are now available.
No spectral assumption is made by this expansion. -/
theorem P2_coefficients(T A:E)(p1 p0:K)(h:(qpoly T A p1 p0)^2=0):
    let P0:=quad T p1 p0
    let C1:=T*A+A*T+p1 • A
    P0^2=0∧P0*C1+C1*P0=0∧P0*A^2+C1^2+A^2*P0=0∧
      C1*A^2+A^2*C1=0∧A^4=0:=by
  let P:=qpoly T A p1 p0
  have h0:P.coeff 0=quad T p1 p0:=by simp [P,quad]
  have h1:P.coeff 1=T*A+A*T+p1 • A:=by simp [P]
  have h2:P.coeff 2=A^2:=qpoly_coeff2 _ _ _ _
  have h3:P.coeff 3=0:=coeff_eq_zero_of_natDegree_lt ((qpoly_deg _ _ _ _).trans_lt (by decide))
  have h4:P.coeff 4=0:=coeff_eq_zero_of_natDegree_lt ((qpoly_deg _ _ _ _).trans_lt (by decide))
  have hh:∀n:Nat,(P*P).coeff n=0:=by
    intro n
    have he:=congrArg (fun q:E[X]=>q.coeff n) h
    simpa [P,pow_two] using he
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [Polynomial.mul_coeff_zero,h0,pow_two] using hh 0
  · simpa [Polynomial.mul_coeff_one,h0,h1] using hh 1
  · have he:=hh 2
    rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>P.coeff i*P.coeff j) 2] at he
    simpa [Finset.sum_range_succ,h0,h1,h2,pow_two,add_comm,add_left_comm,add_assoc] using he
  · have he:=hh 3
    rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>P.coeff i*P.coeff j) 3] at he
    simpa [Finset.sum_range_succ,h0,h1,h2,h3,add_comm,add_left_comm,add_assoc] using he
  · have he: (P*P).coeff (2+2)=P.coeff 2*P.coeff 2:=
      coeff_mul_add_eq_of_natDegree_le (qpoly_deg _ _ _ _) (qpoly_deg _ _ _ _)
    rw [hh,h2,←pow_add] at he
    exact he.symm

#print axioms square_coeff_corner
#print axioms actual_formal_P2
#print axioms P2_coefficients
end P10NativeGuardPencilTransport
