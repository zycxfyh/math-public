import P10NativeGuardPencilTransport
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! UNCOMPILED scalar polynomial witnesses for the no-cross and
distinct-root cases. The polynomial P splits only if a cross root is
already in K. No algebraic closure or original algebra base change. -/
noncomputable section
namespace P10NativeGuardScalarPolys
open Polynomial P10NativeGuardFormalChart
open scoped Polynomial
variable {K R:Type*}[Field K][Ring R][Algebra K R]

def tail(p1 p0:K):K[X]:=X^2+C p1*X+C p0
def crossing(e:K):K[X]:=(X-C e)*(C 2*X-1)
def pval(p1 p0 a:K):K:=a^2+p1*a+p0

@[simp] theorem tail_eval(p1 p0 a:K):(tail p1 p0).eval a=pval p1 p0 a:=by simp [tail,pval]

theorem tail_factor(p1 p0 a:K)(h:pval p1 p0 a=0):
    tail p1 p0=(X-C a)*(X-C (-p1-a)):=by
  have h0:p0=-(a^2+p1*a):=by unfold pval at h;linear_combination h
  rw [tail,h0]
  simp only [map_neg,map_add,map_mul,map_pow,map_sub]
  ring

theorem cross_factor(e:K)(hTwo:(2:K)≠0):
    crossing e=C 2*(X-C e)*(X-C (1/2:K)):=by
  have h:(2:K)*(1/2)=1:=by field_simp
  unfold crossing
  have hh:C (2:K)*C (1/2:K)=1:=by rw [←map_mul,h,map_one]
  calc
    _=C 2*(X-C e)*(X-C (1/2:K))+(X-C e)*(C (2:K)*C (1/2:K)-1):=by ring
    _=_:=by rw [hh,sub_self,mul_zero,add_zero]

/-- Explicit coprimality of distinct linear factors. -/
theorem linear_coprime(r s:K)(h:r≠s):IsCoprime (X-C r) (X-C s):=by
  have hd:r-s≠0:=sub_ne_zero.mpr h
  refine ⟨-C ((r-s)⁻¹),C ((r-s)⁻¹),?_⟩
  have he:C ((r-s)⁻¹)*(C r-C s)=1:=by
    rw [←map_sub,←map_mul,inv_mul_cancel₀ hd,map_one]
  calc
    _=C ((r-s)⁻¹)*(C r-C s):=by ring
    _=1:=he

theorem quadratic_coprime_lin(p1 p0 a:K)(h:pval p1 p0 a≠0):
    IsCoprime (tail p1 p0) (X-C a):=by
  let z:=pval p1 p0 a
  let invz:K:=z⁻¹
  have hz:z≠0:=h
  have he:tail p1 p0=(X-C a)*(X+C (a+p1))+C z:=by
    simp [tail,z,pval,map_add,map_pow,map_mul]
    ring
  refine ⟨C invz,-(C invz*(X+C (a+p1))),?_⟩
  rw [he]
  calc
    _=C invz*C z:=by ring
    _=1:=by rw [←map_mul,show invz*z=1 from inv_mul_cancel₀ hz,map_one]

theorem cross_coprime(p1 p0 e:K)(hTwo:(2:K)≠0)
    (he:pval p1 p0 e≠0)(hh:pval p1 p0 (1/2)≠0):
    IsCoprime (tail p1 p0) (crossing e):=by
  have h2:IsCoprime (tail p1 p0) (C (2:K)):=by
    refine ⟨0,C ((2:K)⁻¹),?_⟩
    simp [←map_mul,inv_mul_cancel₀ hTwo]
  rw [cross_factor e hTwo]
  exact (h2.mul_right (quadratic_coprime_lin p1 p0 e he)).mul_right
    (quadratic_coprime_lin p1 p0 (1/2) hh)

theorem coprime_four {p c:K[X]}(h:IsCoprime p c):IsCoprime p (c^4):=by
  simpa [pow_succ,pow_two,mul_assoc] using ((h.mul_right h).mul_right h).mul_right h

theorem evaluated_commute(D:R)(p q:K[X]):
    Commute (aeval D p) (aeval D q):=by
  change aeval D p*aeval D q=aeval D q*aeval D p
  rw [←map_mul,←map_mul,mul_comm p q]

/-- A Bezout witness eliminates the entire quadratic tail if it has no
crossing root. This works even if P has no root at all over K. -/
theorem no_cross_ann(D:R)(p c:K[X])(hc:IsCoprime p c)
    (hP:(aeval D p)^2=0)(hC:aeval D p*(aeval D c)^4=0):
    aeval D p=0:=by
  obtain ⟨a,b,h⟩:=coprime_four hc
  have hh:=congrArg (aeval D) h
  simp only [map_add,map_mul,map_pow,map_one] at hh
  calc
    aeval D p=aeval D p*1:=by rw [mul_one]
    _=aeval D p*(aeval D a*aeval D p+aeval D b*(aeval D c)^4):=by rw [hh]
    _=aeval D a*(aeval D p)^2+aeval D b*(aeval D p*(aeval D c)^4):=by
      rw [mul_add,←mul_assoc, (evaluated_commute D p a).eq, mul_assoc,
        ←mul_assoc (aeval D p) (aeval D b), (evaluated_commute D p b).eq,
        mul_assoc,pow_two]
    _=0:=by rw [hP,hC,mul_zero,mul_zero,add_zero]

def potential_inverse(c:K)(x:K):K:=(x^3)⁻¹
theorem fourth_times_inverse(c x:K):
    x^4*potential_inverse c x=x:=by
  by_cases h:x=0
  · simp [h,potential_inverse]
  · unfold potential_inverse
    field_simp [h]

def affine_interp(r s a b:K):K[X]:=
  C (a/(r-s))*(X-C s)+C (b/(s-r))*(X-C r)

theorem interp_r(r s a b:K)(h:r≠s):(affine_interp r s a b).eval r=a:=by
  simp [affine_interp]
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm]
theorem interp_s(r s a b:K)(h:r≠s):(affine_interp r s a b).eval s=b:=by
  simp [affine_interp]
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr h.symm]

/-- C^4 times a scalar linear interpolation agrees with C modulo
a distinct-root quadratic, including when either C-value is zero. -/
theorem split_div_resonance(r s:K)(h:r≠s)(c:K[X]):
    ∃L:K[X],(X-C r)*(X-C s)∣c^4*L-c:=by
  let L:=affine_interp r s (potential_inverse r (c.eval r)) (potential_inverse s (c.eval s))
  refine ⟨L,(linear_coprime r s h).mul_dvd ?_ ?_⟩
  · apply Polynomial.dvd_iff_isRoot.mpr
    change (c^4*L-c).eval r=0
    simp [L,interp_r _ _ _ _ h,fourth_times_inverse]
  · apply Polynomial.dvd_iff_isRoot.mpr
    change (c^4*L-c).eval s=0
    simp [L,interp_s _ _ _ _ h,fourth_times_inverse]

/-- P(D)C (D)=0 for distinct P from P(D)^2=0 and P(D)C (D)^4=0.
No matrix spectral decomposition is used in this step. -/
theorem distinct_cross_ann(D:R)(r s:K)(hs:r≠s)(c:K[X])
    (hP:(aeval D ((X-C r)*(X-C s)))^2=0)
    (hC:aeval D ((X-C r)*(X-C s))*(aeval D c)^4=0):
    aeval D ((X-C r)*(X-C s))*aeval D c=0:=by
  let p:K[X]:=(X-C r)*(X-C s)
  obtain ⟨L,k,hk⟩:=split_div_resonance r s hs c
  have hh: (aeval D c)^4*aeval D L-aeval D c=aeval D p*aeval D k:=by
    calc
      _=aeval D (c^4*L-c):=by rw [map_sub,map_mul,map_pow]
      _=aeval D (p*k):=congrArg (aeval D) hk
      _=_:=map_mul _ _ _
  have he:aeval D c=(aeval D c)^4*aeval D L-aeval D p*aeval D k:=by
    rw [←hh];abel
  change aeval D p*aeval D c=0
  change (aeval D p)^2=0 at hP
  change aeval D p*(aeval D c)^4=0 at hC
  rw [he,mul_sub,←mul_assoc,←mul_assoc,hC,←pow_two,hP,zero_mul,zero_mul,sub_self]

/-- Native CRT witnesses for generalized-root projectors, using only
the coprimality of the two distinct linear factors. -/
theorem squared_projector_polys(r s:K)(h:r≠s):
    ∃e f:K[X],e+f=1∧(X-C s)^2∣e∧(X-C r)^2∣f:=by
  let a:K[X]:=X-C r
  let b:K[X]:=X-C s
  have hc:IsCoprime a b:=linear_coprime r s h
  have hc2:IsCoprime (a^2) (b^2):=by
    have hh:IsCoprime (a*a) b:=hc.mul_left hc
    simpa [pow_two] using hh.mul_right hh
  obtain ⟨u,v,he⟩:=hc2
  exact ⟨v*b^2,u*a^2,by rw [add_comm,he],⟨v,mul_comm _ _⟩,⟨u,mul_comm _ _⟩⟩

#print axioms no_cross_ann
#print axioms distinct_cross_ann
#print axioms squared_projector_polys
end P10NativeGuardScalarPolys
