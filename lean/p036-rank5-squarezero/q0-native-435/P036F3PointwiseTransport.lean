import P036F3PointwiseSound
import Mathlib.Tactic.Tauto
/- UNCOMPILED candidate: annihilator transport without constructing quotient
   algebras or using gcd tactics. The certificate's checked Bezout identities
   and exact pair components are the only arithmetic consumers. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert
variable {R : Type*} [Ring R] [Algebra F R]

theorem row_bez (r : Row) (h : good r = true) :
    eqP (add (mul r.U (h0 r.p0 r.p1)) (mul r.V (h1 r.p0 r.p1))) r.H = true := by
  simp only [good, Bool.and_eq_true] at h
  tauto

theorem row_q (r : Row) (h : good r = true) :
    eqP (comp r.Q bpoly) (mul r.H r.Qdiv) = true := by
  simp only [good, Bool.and_eq_true] at h
  tauto

-- M need not be invertible. M is the actual P(D_t) endomorphism;
-- the intertwining relation implements passage modulo its kernel.
theorem quotient_annihilator (r : Row) (h : good r = true)
    (M X B : R) (hb : M*B = ev X bpoly*M)
    (ha0 : ev X (h0 r.p0 r.p1)*M=0)
    (ha1 : ev X (h1 r.p0 r.p1)*M=0) :
    M * ev B r.Q = 0 := by
  have hH : ev X r.H * M = 0 := by
    rw [← ev_eqP X (row_bez r h), ev_add, ev_mul, ev_mul, add_mul,
      mul_assoc, mul_assoc, ha0, ha1, mul_zero, mul_zero, add_zero]
  calc
    M * ev B r.Q = ev (ev X bpoly) r.Q * M :=
      ev_intertwine M B (ev X bpoly) hb r.Q
    _ = ev X (comp r.Q bpoly)*M := by rw [ev_comp]
    _ = 0 := by
      rw [ev_eqP X (row_q r h), ev_mul, ev_pair_comm X r.H r.Qdiv,
        mul_assoc, hH, mul_zero]

theorem kernel_annihilator (r : Row) (h : good r = true) (S Z : R)
    (anti : Z*S=(-S)*Z) (square : Z*Z=sc (r.p1*r.p1-r.p0)-S*S)
    (hf : ev S (fpoly r.p0 r.p1) = 0) :
    ev (ep S Z (BP r.p0 r.p1)) r.K = 0 := by
  let d := r.p1*r.p1-r.p0
  let k := pairComp d r.K (BP r.p0 r.p1)
  have hk0 : eqP k.1 r.raw0 = true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  have hk1 : eqP k.2 r.raw1 = true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  have hd0 : eqP r.raw0 (mul (fpoly r.p0 r.p1) r.Kdiv0) = true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  have hd1 : eqP r.raw1 (mul (fpoly r.p0 r.p1) r.Kdiv1) = true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  have hzero0 : ev S k.1 = 0 := by
    rw [ev_eqP S hk0, ev_eqP S hd0, ev_mul, hf, zero_mul]
  have hzero1 : ev S k.2 = 0 := by
    rw [ev_eqP S hk1, ev_eqP S hd1, ev_mul, hf, zero_mul]
  rw [← ep_comp S Z d anti square]
  change ev S k.1 + ev S k.2*Z = 0
  rw [hzero0, hzero1, zero_mul, zero_add]

-- No independent minus-pair certificate is needed: the same actual
-- relations hold after changing the sign of the generator.
theorem kernel_annihilator_minus (r : Row) (h : good r = true) (S Z : R)
    (anti : Z*S=(-S)*Z) (square : Z*Z=sc (r.p1*r.p1-r.p0)-S*S)
    (hf : ev S (fpoly r.p0 r.p1) = 0) :
    ev (ep S (-Z) (BP r.p0 r.p1)) r.K = 0 := by
  apply kernel_annihilator r h S (-Z) _ _ hf
  · calc (-Z)*S = -(Z*S) := by rw [neg_mul]
         _ = -((-S)*Z) := by rw [anti]
         _ = (-S)*(-Z) := by rw [mul_neg]
  · rw [neg_mul_neg, square]

theorem zero_branch_annihilator (r : Row) (h : good r = true) (T : R)
    (ht : ev T (tpoly r.p0 r.p1)=0) :
    ev (T*T) r.R = 0 := by
  have hr : eqP (comp r.R [0,0,1]) (mul (tpoly r.p0 r.p1) r.Rdiv)=true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  have he : ev T [0,0,1] = T*T := by simp [ev]
  rw [← he, ← ev_comp, ev_eqP T hr, ev_mul, ht, zero_mul]

theorem final_product (r : Row) (h : good r = true) (B : R)
    (hkq : ev B r.K * ev B r.Q = 0) : ev B r.L = 0 := by
  have hL : eqP r.L (mul r.K r.Q) = true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  rw [ev_eqP B hL, ev_mul, hkq]

theorem final_zero_branch (r : Row) (h : good r = true) (B : R)
    (hr : ev B r.R = 0) : ev B r.L = 0 := by
  have hL : eqP r.L (mul r.R r.LdivR) = true := by
    simp only [good, Bool.and_eq_true] at h
    tauto
  rw [ev_eqP B hL, ev_mul, hr, zero_mul]

end P036F3PointwiseSound
