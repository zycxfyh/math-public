import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! UNCOMPILED. Analytic-pencil layer: native polynomial trace recurrence
and degree bound. Actual matrix products are over the two-variable
polynomial ring; derivative acts entrywise, with trace cyclicity. -/
namespace RankFiveHalfRoot
open scoped BigOperators
open MvPolynomial
variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

abbrev BiPoly (K : Type*) [Field K] := MvPolynomial (Fin 2) K
abbrev PMat (K I : Type*) [Field K] := Matrix I I (BiPoly K)

noncomputable def dmat (i : Fin 2) (A : PMat K I) : PMat K I :=
  fun r s => pderiv i (A r s)

theorem dmat_mul (i : Fin 2) (A B : PMat K I) :
    dmat i (A*B)=dmat i A*B+A*dmat i B := by
  ext r s
  simp [dmat,Matrix.mul_apply,Matrix.add_apply,pderiv_mul,map_sum,Finset.sum_add_distrib,mul_comm,add_comm]

theorem dmat_trace (i : Fin 2) (A : PMat K I) :
    pderiv i A.trace=(dmat i A).trace := by
  simp [Matrix.trace,Matrix.diag,dmat,map_sum]

/-- A PDeriv is never moved past a matrix product as if matrices commute.
Cyclicity is used only after applying trace. -/
theorem trace_dpow_aux (i : Fin 2) (H : PMat K I) (n k : ℕ) :
    (H^k*dmat i (H^(n+1))).trace =
      ((n+1):BiPoly K)*(H^(k+n)*dmat i H).trace := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,dmat_mul,mul_add,Matrix.trace_add]
    have hcyc : (H^k*(dmat i (H^(n+1))*H)).trace =
        (H^(k+1)*dmat i (H^(n+1))).trace := by
      calc
        _ = (H*(H^k*dmat i (H^(n+1)))).trace := Matrix.trace_mul_cycle' _ _ _
        _ = _ := by rw [←mul_assoc,←pow_succ']
    rw [hcyc,ih (k+1)]
    rw [←mul_assoc,←pow_add]
    rw [show k+1+n=k+(n+1) by omega]
    push_cast
    ring

theorem trace_dpow (i : Fin 2) (H : PMat K I) (n : ℕ) :
    pderiv i ((H^(n+1)).trace)=((n+1):BiPoly K)*(H^n*dmat i H).trace := by
  rw [dmat_trace]
  simpa using trace_dpow_aux i H n 0

/-- Total-degree control follows directly from the exact coefficient rule,
including the zero-polynomial boundary (truncated subtraction in ℕ). -/
theorem pderiv_totalDegree_le_pred (i : Fin 2) (p : BiPoly K) :
    (pderiv i p).totalDegree≤p.totalDegree-1 := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro m hm
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hne : p.coeff (m+Finsupp.single i 1)≠0 := by
    intro hz
    exact hc (by rw [hz,zero_mul])
  have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)] at hd
  simp [Finsupp.sum_single_index] at hd
  change m.sum (fun _ e=>e)≤p.totalDegree-1
  omega

noncomputable def polyPencil (Z P R : Matrix I I K) : PMat K I :=
  Z.map C + (X 0 : BiPoly K) • P.map C + (X 1 : BiPoly K) • R.map C

theorem dmat_pencil_left (Z P R : Matrix I I K) :
    dmat 0 (polyPencil Z P R)=P.map C := by
  ext r s
  simp [dmat,polyPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    pderiv_mul,pderiv_C,pderiv_X_self,pderiv_X_of_ne]

theorem dmat_pencil_right (Z P R : Matrix I I K) :
    dmat 1 (polyPencil Z P R)=R.map C := by
  ext r s
  simp [dmat,polyPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    pderiv_mul,pderiv_C,pderiv_X_self,pderiv_X_of_ne]

set_option maxHeartbeats 800000 in
/-- Exact evaluation of the universal matrix equation; the field is
infinite by char0, so polynomial equality follows entrywise. -/
theorem universal_pencil_poly_eq (Z P R : Matrix I I K)
    (h : ∀ a b : K,let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0) :
    let H := polyPencil Z P R
    (2:BiPoly K) • H^4+H*H*P.map C+
      ((2:BiPoly K)*(X 0 : BiPoly K)) • (H*H*R.map C)+H*R.map C=0 := by
  let H:=polyPencil Z P R
  apply Matrix.ext
  intro r s
  letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  apply MvPolynomial.funext
  intro x
  let f : BiPoly K →+* K := eval x
  let F : PMat K I →+* Matrix I I K := f.mapMatrix
  have hsm (a : BiPoly K) (A : PMat K I) : F (a • A)=f a • F A :=
    Matrix.map_smul' f a A f.map_mul
  have hC (A : Matrix I I K) : F (A.map C)=A := by
    apply Matrix.ext
    intro i j
    change f (C (A i j))=A i j
    exact eval_C (f:=x) _
  have hH : F H=Z+x 0 • P+x 1 • R := by
    change F (Z.map C + (X 0 : BiPoly K) • P.map C + (X 1 : BiPoly K) • R.map C)=_
    rw [map_add,map_add,hsm,hsm,hC,hC,hC]
    simp [f]
  have hf : F ((2:BiPoly K) • H^4+H*H*P.map C+
      ((2:BiPoly K)*(X 0 : BiPoly K)) • (H*H*R.map C)+H*R.map C)=0 := by
    simp only [map_add,hsm,map_mul,map_pow,hH,hC]
    simp only [f,map_ofNat,eval_X]
    exact h (x 0) (x 1)
  have he := congrArg (fun A : Matrix I I K => A r s) hf
  change f _ = f _
  simpa only [F,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.zero_apply,map_zero] using he

/-- Trace of the polynomial equation multiplied by H^k. -/
theorem trace_pencil_recurrence_raw (H A B : PMat K I)
    (h : (2:BiPoly K) • H^4+H*H*A+
      ((2:BiPoly K)*(X 0 : BiPoly K)) • (H*H*B)+H*B=0) (k : ℕ) :
    (2:BiPoly K)*(H^(k+4)).trace+(H^(k+2)*A).trace+
      ((2:BiPoly K)*(X 0 : BiPoly K))*(H^(k+2)*B).trace+(H^(k+1)*B).trace=0 := by
  have hh := congrArg (fun M : PMat K I=>(H^k*M).trace) h
  simp only [mul_add,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    mul_zero,Matrix.trace_zero] at hh
  have h4 : H^k*H^4=H^(k+4) := (pow_add H k 4).symm
  have h2 (T : PMat K I) : H^k*(H*H*T)=H^(k+2)*T := by
    simp only [pow_add,pow_two,mul_assoc]
  have h1 (T : PMat K I) : H^k*(H*T)=H^(k+1)*T := by
    simp only [pow_succ,mul_assoc]
  rw [h4,h2,h2,h1] at hh
  exact hh

/-- A nonzero scalar multiple of a polynomial has the same degree bound
in the inverse direction. This avoids a Field instance on polynomials. -/
theorem totalDegree_le_of_scalar_mul (p : BiPoly K) (c : K) (hc : c≠0) (d : ℕ)
    (h : (c • p).totalDegree≤d) : p.totalDegree≤d := by
  have hp : c⁻¹ • (c • p)=p := by
    rw [smul_smul,inv_mul_cancel₀ hc,one_smul]
  rw [←hp]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans h

/-- Every trace power n≥2 has total degree at most three if the exact
pencil identity holds. The same proof works for all n, not a finite
matrix sample. -/
theorem pencil_trace_degree_le_three (Z P R : Matrix I I K)
    (h : ∀ a b : K,let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0) :
    ∀ n≥2, ((polyPencil Z P R)^n).trace.totalDegree≤3 := by
  let H:=polyPencil Z P R
  have hh := universal_pencil_poly_eq Z P R h
  have hEntry (r s : I) : (H r s).totalDegree≤1 := by
    simp only [H,polyPencil,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_add _ _).trans
      apply max_le
      · simp
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hpow : ∀ n (r s : I), ((H^n) r s).totalDegree≤n := by
    intro n
    induction n with
    | zero =>
      intro r s
      by_cases he : r=s <;> simp [Matrix.one_apply,he]
    | succ n ih =>
      intro r s
      rw [pow_succ,Matrix.mul_apply]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by have h1:=ih r i; have h2:=hEntry i s; omega)
  have hbase (n : ℕ) : ((H^n).trace).totalDegree≤n := by
    unfold Matrix.trace Matrix.diag
    exact MvPolynomial.totalDegree_finsetSum_le (fun i _=>hpow n i i)
  have hdP (n : ℕ) :
      pderiv 0 ((H^(n+1)).trace)=((n+1):K) • (H^n*P.map C).trace := by
    rw [trace_dpow,dmat_pencil_left]
    simp [MvPolynomial.smul_eq_C_mul]
  have hdR (n : ℕ) :
      pderiv 1 ((H^(n+1)).trace)=((n+1):K) • (H^n*R.map C).trace := by
    rw [trace_dpow,dmat_pencil_right]
    simp [MvPolynomial.smul_eq_C_mul]
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n≤3
    · exact (hbase n).trans hn3
    · have hn4 : 4≤n := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn4
      have h23 := ih (k+3) (by omega) (by omega)
      have h22 := ih (k+2) (by omega) (by omega)
      change (H^(k+2+1)).trace.totalDegree≤3 at h23
      change (H^(k+1+1)).trace.totalDegree≤3 at h22
      have hP : (H^(k+2)*P.map C).trace.totalDegree≤2 := by
        apply totalDegree_le_of_scalar_mul _ ((k+3):K) (by exact_mod_cast (by omega : k+3≠0))
        rw [show ((k+3):K)=((↑(k+2):K)+1) by push_cast <;> ring,←hdP (k+2)]
        exact (pderiv_totalDegree_le_pred 0 ((H^(k+2+1)).trace)).trans (by omega)
      have hR1 : (H^(k+2)*R.map C).trace.totalDegree≤2 := by
        apply totalDegree_le_of_scalar_mul _ ((k+3):K) (by exact_mod_cast (by omega : k+3≠0))
        rw [show ((k+3):K)=((↑(k+2):K)+1) by push_cast <;> ring,←hdR (k+2)]
        exact (pderiv_totalDegree_le_pred 1 ((H^(k+2+1)).trace)).trans (by omega)
      have hR2 : (H^(k+1)*R.map C).trace.totalDegree≤2 := by
        apply totalDegree_le_of_scalar_mul _ ((k+2):K) (by exact_mod_cast (by omega : k+2≠0))
        rw [show ((k+2):K)=((↑(k+1):K)+1) by push_cast <;> ring,←hdR (k+1)]
        exact (pderiv_totalDegree_le_pred 1 ((H^(k+1+1)).trace)).trans (by omega)
      have hraw := trace_pencil_recurrence_raw H (P.map C) (R.map C) hh k
      have hTwo : (2:BiPoly K)=C (2:K) := (map_ofNat (C : K →+* BiPoly K) 2).symm
      have hdegree : (((2:BiPoly K)*(X 0 : BiPoly K))*(H^(k+2)*R.map C).trace).totalDegree≤3 := by
        apply (MvPolynomial.totalDegree_mul _ _).trans
        have hm := MvPolynomial.totalDegree_mul (2:BiPoly K) (X 0 : BiPoly K)
        have hm2 : (((2:BiPoly K)*(X 0 : BiPoly K))).totalDegree≤1 := by
          rw [hTwo,totalDegree_C,totalDegree_X,zero_add] at hm
          rw [hTwo]
          exact hm
        omega
      have htail :
          ((H^(k+2)*P.map C).trace+
            ((2:BiPoly K)*(X 0 : BiPoly K))*(H^(k+2)*R.map C).trace+
            (H^(k+1)*R.map C).trace).totalDegree≤3 := by
        apply (MvPolynomial.totalDegree_add _ _).trans
        apply max_le
        · apply (MvPolynomial.totalDegree_add _ _).trans
          omega
        · omega
      have hscaled : (2:K) • (H^(k+4)).trace =
          -((H^(k+2)*P.map C).trace+
            ((2:BiPoly K)*(X 0 : BiPoly K))*(H^(k+2)*R.map C).trace+
            (H^(k+1)*R.map C).trace) := by
        have hr : (2:BiPoly K)*(H^(k+4)).trace +
            ((H^(k+2)*P.map C).trace+
              ((2:BiPoly K)*(X 0 : BiPoly K))*(H^(k+2)*R.map C).trace+
              (H^(k+1)*R.map C).trace)=0 := by simpa [add_assoc] using hraw
        rw [MvPolynomial.smul_eq_C_mul,←hTwo]
        exact eq_neg_iff_add_eq_zero.mpr hr
      have hdeg : ((2:K) • (H^(k+4)).trace).totalDegree≤3 := by
        rw [hscaled]
        let q := (H^(k+2)*P.map C).trace+((2:BiPoly K)*(X 0 : BiPoly K))*(H^(k+2)*R.map C).trace+(H^(k+1)*R.map C).trace
        change (-q).totalDegree≤3
        have hn : -q=(C (-1:K) : BiPoly K)*q := by rw [map_neg,map_one,neg_mul,one_mul]
        rw [hn]
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact htail)
      have hfinal := totalDegree_le_of_scalar_mul ((H^(k+4)).trace) (2:K) (by norm_num) 3 hdeg
      simpa [Nat.add_comm] using hfinal

-- #print axioms trace_dpow
-- #print axioms pderiv_totalDegree_le_pred
-- #print axioms universal_pencil_poly_eq
-- #print axioms pencil_trace_degree_le_three
end RankFiveHalfRoot
