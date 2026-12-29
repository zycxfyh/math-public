import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace RankFiveSharpThreeCore
open Polynomial
variable {K:Type*} [Field K]

/-- Polynomial presentation of a regular three-step nilpotent W-pencil:
T is the lower shift, w0=e1, e²=e+n, B is lower triangular. -/
structure Params (K:Type*) where
  eps : K
  b1 : K
  b2 : K
  b3 : K
  l : K
  m : K
  t : K
  a1 : K
  a2 : K
  a3 : K

abbrev Vec (K:Type*) [Field K] := Fin 3 → Polynomial K
def r (d:Params K) : Polynomial K := C d.l+X
def s (d:Params K) : Polynomial K := C d.m+X
def alpha (d:Params K) : Polynomial K := 1+C (2*d.eps-1)*X
def c1 (d:Params K) : Polynomial K := (C d.b1-C d.eps)*(2*C d.b1-1)
def c2 (d:Params K) : Polynomial K := (C d.b2-C d.eps)*(2*C d.b2-1)
def c3 (d:Params K) : Polynomial K := (C d.b3-C d.eps)*(2*C d.b3-1)
def D (d:Params K) (z:Vec K) : Vec K :=
  ![C d.b1*z 0,r d*z 0+C d.b2*z 1,C d.t*z 0+s d*z 1+C d.b3*z 2]
def Y (d:Params K) (w:Fin 3→K) : Vec K :=
  ![C d.a1+X*C (1+(2*d.b1-1)*d.a1)+X^2*C (d.b1+d.eps-1)+c1 d*C (w 0),
    C d.a2+X*C ((2*d.b2-1)*d.a2+2*d.l*d.a1)+X^2*C (d.l+2*d.a1)+X^3+
      (alpha d+r d*(2*(C d.b1+C d.b2-C d.eps)-1))*C (w 0)+c2 d*C (w 1),
    C d.a3+X*C ((2*d.b3-1)*d.a3+2*d.t*d.a1+2*d.m*d.a2)+X^2*C (d.t+2*d.a2)+
      (C d.t*(2*(C d.b1+C d.b3-C d.eps)-1)+2*r d*s d)*C (w 0)+
      (alpha d+s d*(2*(C d.b2+C d.b3-C d.eps)-1))*C (w 1)+c3 d*C (w 2)]
def z (d:Params K) (w:Fin 3→K) : Vec K := fun i=>D d (Y d w) i-C d.b1*Y d w i
def g1 (d:Params K) : Polynomial K := r d*s d+C d.t*(C d.b3-C d.b2)
def g2 (d:Params K) : Polynomial K := s d*(C d.b3-C d.b1)
def g3 (d:Params K) : Polynomial K := (C d.b3-C d.b1)*(C d.b3-C d.b2)
def H (d:Params K) (w:Fin 3→K) : Polynomial K :=
  g1 d*Y d w 0+g2 d*Y d w 1+g3 d*Y d w 2
def unit (i:Fin 3) : Fin 3→K := fun j=>if j=i then 1 else 0

theorem r_nonzero (d:Params K) : r d≠0 := by
  intro hh
  have hr:=congrArg (fun p:Polynomial K=>p.coeff 1) hh
  simpa [r] using hr

theorem alpha_nonzero (d:Params K) : alpha d≠0 := by
  intro hh
  have hr:=congrArg (fun p:Polynomial K=>p.eval 0) hh
  simpa [alpha] using hr

theorem y1_nonzero (d:Params K) : Y d 0 0≠0 := by
  intro hh
  have h0:=congrArg (fun p:Polynomial K=>p.coeff 0) hh
  have ha:d.a1=0:=by simpa [Y,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow] using h0
  have h1:=congrArg (fun p:Polynomial K=>p.coeff 1) hh
  simpa [Y,ha,Polynomial.coeff_mul_C,Polynomial.coeff_X_pow,Polynomial.coeff_X_pow_mul'] using h1

theorem g1_nonzero (d:Params K) : g1 d≠0 := by
  have hform:g1 d=X^2+C (d.l+d.m)*X+C (d.l*d.m+d.t*(d.b3-d.b2)) := by
    simp only [g1,r,s,map_add,map_sub,map_mul] <;> ring
  intro hh
  rw [hform] at hh
  have he:=congrArg (fun p:Polynomial K=>p.coeff 2) hh
  simpa [Polynomial.coeff_X_pow,Polynomial.coeff_C_mul] using he

theorem z_first (d:Params K) (w:Fin 3→K) : z d w 0=0 := by
  simp [z,D]
theorem z_second (d:Params K) (w:Fin 3→K) :
    z d w 1=r d*Y d w 0+(C d.b2-C d.b1)*Y d w 1 := by
  simp [z,D] <;> ring

theorem z_w2_diff (d:Params K) :
    z d (unit 1) 1-z d 0 1=(C d.b2-C d.b1)*c2 d := by
  simp [z_second,Y,unit] <;> ring
theorem z_w1_diff (d:Params K) :
    z d (unit 0) 1-z d 0 1=r d*c2 d+(C d.b2-C d.b1)*alpha d := by
  simp [z_second,Y,unit,c1,c2] <;> ring

theorem z_second_some_nonzero (d:Params K) : ∃w:Fin 3→K,z d w 1≠0 := by
  by_cases hb:d.b2=d.b1
  · refine ⟨0,?_⟩
    simpa [z_second,hb] using mul_ne_zero (r_nonzero d) (y1_nonzero d)
  · by_contra! h
    have hn:(C d.b2-C d.b1:Polynomial K)≠0 := by
      rw [←map_sub]; exact fun hh=>hb (sub_eq_zero.mp (C_injective (by simpa using hh)))
    have hc:c2 d=0 := by
      have hh:=z_w2_diff d
      rw [h,h,sub_self] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hn
    have hh:=z_w1_diff d
    rw [h,h,sub_self,hc,mul_zero,zero_add] at hh
    exact (mul_ne_zero hn (alpha_nonzero d)) hh.symm

theorem H_w3_diff (d:Params K) : H d (unit 2)-H d 0=g3 d*c3 d := by
  simp [H,Y,unit] <;> ring
theorem H_w2_diff (d:Params K) : H d (unit 1)-H d 0=alpha d*g3 d+c3 d*g2 d := by
  simp [H,Y,unit,g2,g3,c2,c3] <;> ring
theorem H_w1_diff (d:Params K) : H d (unit 0)-H d 0=alpha d*g2 d+c3 d*g1 d := by
  simp [H,Y,unit,g1,g2,g3,c1,c3] <;> ring

theorem H_some_nonzero (d:Params K) : ∃w:Fin 3→K,H d w≠0 := by
  by_contra! hh
  have h3:=H_w3_diff d
  have h2:=H_w2_diff d
  have h1:=H_w1_diff d
  rw [hh,hh,sub_self] at h3 h2 h1
  by_cases hc:c3 d=0
  · rw [hc,zero_mul,add_zero] at h2 h1
    have hg3: g3 d=0 := (mul_eq_zero.mp h2.symm).resolve_left (alpha_nonzero d)
    have hg2: g2 d=0 := (mul_eq_zero.mp h1.symm).resolve_left (alpha_nonzero d)
    have hz:=hh 0
    have hz':g1 d*Y d 0 0=0:=by simpa only [H,hg2,hg3,zero_mul,add_zero] using hz
    exact (mul_ne_zero (g1_nonzero d) (y1_nonzero d)) hz'
  · have hg3: g3 d=0 := (mul_eq_zero.mp h3.symm).resolve_right hc
    rw [hg3,mul_zero,zero_add] at h2
    have hg2: g2 d=0 := (mul_eq_zero.mp h2.symm).resolve_left hc
    rw [hg2,mul_zero,zero_add] at h1
    exact (mul_ne_zero hc (g1_nonzero d)) h1.symm

/-- Avoid determinant expansion entirely: a monic quadratic relation
first forces b1 to be a root using the nonzero first coordinate, then
forces b2 to be the other root using the nonzero second coordinate of
(D-b1)y, including when b1=b2. The resulting third coordinate is H. -/
theorem quadratic_impossible (d:Params K) (p q:K)
    (h:∀w:Fin 3→K,∀i:Fin 3,
      D d (D d (Y d w)) i+C p*D d (Y d w) i+C q*Y d w i=0) : False := by
  have hp:(C d.b1*C d.b1+C p*C d.b1+C q:Polynomial K)=0 := by
    have hh:=h 0 0
    simp [D] at hh
    have hz:(C d.b1*C d.b1+C p*C d.b1+C q)*Y d 0 0=0 := by
      linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_right (y1_nonzero d)
  have hfactor(w:Fin 3→K)(i:Fin 3):
      D d (z d w) i+(C p+C d.b1)*z d w i=0 := by
    calc
      _=D d (D d (Y d w)) i+C p*D d (Y d w) i+C q*Y d w i-
          (C d.b1*C d.b1+C p*C d.b1+C q)*Y d w i := by
        fin_cases i <;> simp [z,D] <;> ring
      _=0:=by rw [h w i,hp,zero_mul,sub_self]
  obtain ⟨w,hw⟩:=z_second_some_nonzero d
  have hb:(C d.b2+C p+C d.b1:Polynomial K)=0 := by
    have hh:=hfactor w 1
    have he:D d (z d w) 1=C d.b2*z d w 1 := by simp [D,z_first]
    rw [he] at hh
    have hz:(C d.b2+C p+C d.b1)*z d w 1=0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_right hw
  have he:(C p+C d.b1:Polynomial K)= -C d.b2 := by linear_combination hb
  obtain ⟨w',hw'⟩:=H_some_nonzero d
  have hh:=hfactor w' 2
  rw [he] at hh
  apply hw'
  calc
    H d w'=D d (z d w') 2+(-C d.b2)*z d w' 2 := by
      simp [H,g1,g2,g3,z,D] <;> ring
    _=0:=hh

#print axioms y1_nonzero
#print axioms z_second_some_nonzero
#print axioms H_some_nonzero
#print axioms quadratic_impossible
end RankFiveSharpThreeCore
