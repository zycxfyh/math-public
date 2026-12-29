import P036F3PointwiseTransport
/- UNCOMPILED. Actual pointwise F1 identities only. No interpolation over F3.
   A single sign-parametric calculation supplies both invariant kernels. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert
variable {R : Type*} [Ring R] [Algebra F R]

theorem inter_mul (M X Y U V : R) (h : M*X=Y*M) (k : M*U=V*M) :
    M*(X*U) = (Y*V)*M := by
  rw [← mul_assoc M X U, h, mul_assoc Y M U, k, mul_assoc]

theorem inter_add (M X Y U V : R) (h : M*X=Y*M) (k : M*U=V*M) :
    M*(X+U) = (Y+V)*M := by rw [mul_add, add_mul, h, k]

theorem inter_neg (M X Y : R) (h : M*X=Y*M) : M*(-X)=(-Y)*M := by
  rw [mul_neg, neg_mul, h]

theorem inter_sub (M X Y U V : R) (h : M*X=Y*M) (k : M*U=V*M) :
    M*(X-U) = (Y-V)*M := by rw [mul_sub, sub_mul, h, k]

theorem inter_one (M : R) : M*(1:R)=1*M := by simp

def aPoly : P := [2,0,1]
def f0poly : P := [1,1,2]
def f1poly : P := [2,1,1]
def g0poly : P := mul [0,1] (mul [2,1] (mul [1,1] [1,1]))
def g1poly : P := mul [2,1] (mul [1,1] (mul [1,1] [1,1]))

theorem evalAP (X : R) : ev X aPoly = X*X-1 := by
  have h : (2:F)=-1 := by decide
  simp [aPoly, ev, h] <;> noncomm_ring

theorem evalF0 (X : R) : ev X f0poly = 1+X-X*X := by
  have h : (2:F)=-1 := by decide
  simp [f0poly, ev, h] <;> noncomm_ring

theorem evalF1 (X : R) : ev X f1poly = X*X+X-1 := by
  have h : (2:F)=-1 := by decide
  simp [f1poly, ev, h] <;> noncomm_ring

theorem char_three (R : Type*) [Ring R] [Algebra F R] : (3:R)=0 := by
  have h : (1:F)+1+1=0 := by decide
  have hh:=congrArg (algebraMap F R) h
  simp only [map_add,map_one,map_zero] at hh
  calc (3:R)=1+1+1 := by norm_num
       _=0 := hh

theorem evalB (X : R) : ev X bpoly = X*ev X f1poly := by
  rw [evalF1]
  have h : (2:F)=-1 := by decide
  simp [bpoly, ev, h] <;> noncomm_ring

theorem factor0 : eqP (sub [1] (mul f0poly f0poly)) (neg g0poly)=true := by
  decide

theorem factor1 : eqP (sub (add (neg aPoly) [1]) (mul f1poly f1poly))
    (neg g1poly)=true := by decide

theorem eval_factor0 (X : R) : 1-ev X f0poly*ev X f0poly = -ev X g0poly := by
  simpa [ev_sub, ev_mul, ev_neg, ev] using ev_eqP (R:=R) X factor0

theorem eval_factor1 (X : R) :
    -ev X aPoly+1-ev X f1poly*ev X f1poly = -ev X g1poly := by
  simpa [ev_sub, ev_add, ev_mul, ev_neg, ev] using ev_eqP (R:=R) X factor1

-- One sign of the original F1 equation. Swapping A→−A gets the other.
-- M = P(T+A); the final two equations imply Q(B±) maps to ker M.
theorem pointwise_side (r : Row) (hr : good r = true) (T A : R)
  (hzero : ev T (Ppoly r.p0 r.p1)*(1-T*T)=0)
  (hplus : ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0)
  (hminus : ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0) :
    let X:=T+A
    let M:=ev X (Ppoly r.p0 r.p1)
    M*A=ev X aPoly*M ∧ M*T=ev X f0poly*M ∧
    M*ev ((T-A)*(T+A)) r.Q=0 ∧ M*ev ((T+A)*(T-A)) r.Q=0 := by
  let X := T+A
  let M := ev X (Ppoly r.p0 r.p1)
  let C := ev X aPoly
  let Y := ev X f0poly
  let Z := ev X f1poly
  have hMX : M*X = X*M := (ev_self_comm X _).symm
  have hp : M*(A+1-X*X)=0 := hplus
  have hMA : M*A = C*M := by
    have h : M*(X*X-1)=(X*X-1)*M :=
      inter_sub M (X*X) (X*X) 1 1 (inter_mul M X X X X hMX hMX) (inter_one M)
    rw [show C=X*X-1 from evalAP X]
    calc
      M*A = M*(A+1-X*X)+M*(X*X-1) := by noncomm_ring
      _ = _ := by rw [hp, zero_add, h]
  have hMT : M*T=Y*M := by
    have hT : T=X-A := by dsimp [X]; abel
    have hY : Y=X-C := by rw [show Y=1+X-X*X from evalF0 X, show C=X*X-1 from evalAP X]; abel
    rw [hT, hY]
    exact inter_sub M X X A C hMX hMA
  have hME : M*(T-A)=Z*M := by
    have hc : (3:R)=0 := char_three R
    have hc2 : (2:R) = -1 := by
      calc (2:R) = 3-1 := by norm_num
           _ = -1 := by rw [hc]; simp
    have hZ : Z=Y-C := by
      rw [show Z=X*X+X-1 from evalF1 X, show Y=1+X-X*X from evalF0 X,
        show C=X*X-1 from evalAP X]
      -- Y−C = X+2−2X² = X−1+X² in F3.
      calc
        X*X+X-1 = X + (2:R) - (2:R)*(X*X) := by rw [hc2, neg_one_mul]; abel
        _ = 1+X-X*X-(X*X-1) := by noncomm_ring <;> norm_num [two_nsmul] <;> abel
    rw [hZ]
    exact inter_sub M T Y A C hMT hMA
  have h0int := inter_mul M (ev T (Ppoly r.p0 r.p1))
    (ev Y (Ppoly r.p0 r.p1)) (1-T*T) (1-Y*Y)
    (ev_intertwine M T Y hMT _) (inter_sub M 1 1 (T*T) (Y*Y)
      (inter_one M) (inter_mul M T Y T Y hMT hMT))
  have hz0 : ev Y (Ppoly r.p0 r.p1)*(1-Y*Y)*M=0 := by
    rw [← h0int, hzero, mul_zero]
  have ha0 : ev X (h0 r.p0 r.p1)*M=0 := by
    have hf : 1-Y*Y = -ev X g0poly := eval_factor0 X
    rw [hf, mul_neg, neg_mul] at hz0
    change ev X (mul (comp (Ppoly r.p0 r.p1) f0poly) g0poly)*M=0
    rw [ev_mul, ev_comp]
    exact neg_eq_zero.mp hz0
  have h1int := inter_mul M (ev (T-A) (Ppoly r.p0 r.p1))
    (ev Z (Ppoly r.p0 r.p1)) (-A+1-(T-A)*(T-A)) (-C+1-Z*Z)
    (ev_intertwine M (T-A) Z hME _)
    (inter_sub M (-A+1) (-C+1) ((T-A)*(T-A)) (Z*Z)
      (inter_add M (-A) (-C) 1 1 (inter_neg M A C hMA) (inter_one M))
      (inter_mul M (T-A) Z (T-A) Z hME hME))
  have hz1 : ev Z (Ppoly r.p0 r.p1)*(-C+1-Z*Z)*M=0 := by
    rw [← h1int, hminus, mul_zero]
  have ha1 : ev X (h1 r.p0 r.p1)*M=0 := by
    have hf : -C+1-Z*Z = -ev X g1poly := eval_factor1 X
    rw [hf, mul_neg, neg_mul] at hz1
    change ev X (mul (comp (Ppoly r.p0 r.p1) f1poly) g1poly)*M=0
    rw [ev_mul, ev_comp]
    exact neg_eq_zero.mp hz1
  have hB : M*((T+A)*(T-A))=(ev X bpoly)*M := by
    rw [evalB]
    exact inter_mul M X X (T-A) Z hMX hME
  have hB' : M*((T-A)*(T+A))=(ev X bpoly)*M := by
    rw [evalB, ev_self_comm X f1poly]
    exact inter_mul M (T-A) Z X X hME hMX
  exact ⟨hMA,hMT,quotient_annihilator r hr M X _ hB' ha0 ha1,
    quotient_annihilator r hr M X _ hB ha0 ha1⟩

end P036F3PointwiseSound
