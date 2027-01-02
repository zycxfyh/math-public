import RankFiveHalfRootTracePolynomial
import RankFiveHalfRootSpectralTrace
import RankFiveHalfRootInterpolation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Module

/-! UNCOMPILED. The analytic nilpotent-pencil implication, with no
hypothesized spectral data: actual trace-power spectrum from eigenline
induction, finite interpolation, shifted distinct moments. -/
namespace RankFiveHalfRoot
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

theorem evalBi_trace_pencil (Z P R : Matrix I I K) (a b : K) (n : ℕ) :
    evalBi (((polyPencil Z P R)^n).trace) a b =
      ((Z+a • P+b • R)^n).trace := by
  let ev : BiPoly K→+*K := MvPolynomial.eval (gridPoint a b)
  have he : (polyPencil Z P R).map ev=Z+a • P+b • R := by
    ext i j
    simp [ev,polyPencil,gridPoint,Matrix.add_apply,Matrix.smul_apply,
      Matrix.map_apply,smul_eq_mul,map_add,map_mul]
  change ev (((polyPencil Z P R)^n).trace)=_
  have htr : ev (((polyPencil Z P R)^n).trace)=(((polyPencil Z P R)^n).map ev).trace := by
    simp [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
  rw [htr,Matrix.map_pow,he]

theorem matrix_spectral_trace_data [IsAlgClosed K] (A : Matrix I I K) :
    ∃ s : Multiset K,s.card=Fintype.card I ∧
      (∀ n : ℕ,(A^n).trace=(s.map (fun x=>x^n)).sum) ∧
      ((∀ x∈s,x=0)→A^(Fintype.card I)=0) := by
  obtain ⟨s,hs,ht,hz⟩ := spectral_trace_data A.mulVecLin
  have hd : Module.finrank K (I→K)=Fintype.card I := Module.finrank_fintype_fun_eq_card K
  refine ⟨s,hs.trans hd,?_,?_⟩
  · intro n
    rw [←Matrix.trace_mulVecLin_eq,←Matrix.toLin'_apply',Matrix.toLin'_pow,Matrix.toLin'_apply']
    exact ht n
  · intro hall
    have h := hz hall
    rw [hd] at h
    apply (Matrix.toLin' : Matrix I I K ≃ₗ[K] (I→K)→ₗ[K](I→K)).injective
    rw [Matrix.toLin'_pow,Matrix.toLin'_apply',h,map_zero]

/-- Actual affine pencil nilpotence over a closed characteristic-zero
field. Valid in arbitrary finite dimension (the later common-kernel
proof uses dimension precisely four). -/
theorem affine_pencil_nilpotent_closed [IsAlgClosed K]
    (Z P R : Matrix I I K)
    (h : ∀ a b : K,let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0) :
    ∀ a b : K,(Z+a • P+b • R)^(Fintype.card I)=0 := by
  classical
  let H := polyPencil Z P R
  let p := fun n : ℕ=>(H^n).trace
  choose s hcard ht hz using
    (fun a b : K => matrix_spectral_trace_data (Z+a • P+b • R))
  have hdeg (n : ℕ) (hn:n≥2) : (p n).totalDegree≤3 :=
    pencil_trace_degree_le_three Z P R h n hn
  have htrace (a b : K) (n : ℕ) : evalBi (p n) a b=((s a b).map (fun x=>x^n)).sum :=
    (evalBi_trace_pencil Z P R a b n).trans (ht a b n)
  have hconst := constant_trace_polynomials p s (Fintype.card I) hdeg htrace hcard
  have hD (i : Fin 2) (n : ℕ) : pderiv i (p n)=0 := by
    obtain ⟨c,hc⟩ := hconst n
    rw [hc,pderiv_C]
  have hpoly : (2:BiPoly K) • H^4+H*H*P.map C+
      ((2:BiPoly K)*X 0) • (H*H*R.map C)+H*R.map C=0 :=
    universal_pencil_poly_eq Z P R h
  have hn0 (n : ℕ) (hn : n≠0) : (n:BiPoly K)≠0 := by
    intro hz
    have hh := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0:K))) hz
    simp only [map_natCast,map_zero] at hh
    exact (Nat.cast_ne_zero.mpr hn) hh
  have hPzero (k : ℕ) : (H^(k+2)*P.map C).trace=0 := by
    have hder := trace_dpow 0 H (k+2)
    change pderiv 0 (p (k+2+1)) =
      ((↑(k+2):BiPoly K)+1)*(H^(k+2)*dmat 0 H).trace at hder
    rw [hD,dmat_pencil_left] at hder
    exact (mul_eq_zero.mp hder.symm).resolve_left
      (by rw [←Nat.cast_succ]; exact hn0 _ (by omega))
  have hRzero (k : ℕ) : (H^(k+1)*R.map C).trace=0 := by
    have hder := trace_dpow 1 H (k+1)
    change pderiv 1 (p (k+1+1)) =
      ((↑(k+1):BiPoly K)+1)*(H^(k+1)*dmat 1 H).trace at hder
    rw [hD,dmat_pencil_right] at hder
    exact (mul_eq_zero.mp hder.symm).resolve_left
      (by rw [←Nat.cast_succ]; exact hn0 _ (by omega))
  have hzero (k : ℕ) : p (k+4)=0 := by
    have hraw := trace_pencil_recurrence_raw H (P.map C) (R.map C) hpoly k
    rw [hPzero k,show k+2=(k+1)+1 by omega,hRzero (k+1),hRzero k,
      mul_zero,add_zero,add_zero,add_zero] at hraw
    exact (mul_eq_zero.mp hraw).resolve_left (hn0 2 (by decide))
  intro a b
  let S:=(s a b).toFinset.erase 0
  have hm (n : ℕ) (hn:n<S.card) :
      (∑ x∈S,((s a b).count x:K)*x^(4+n))=0 := by
    rw [←multiset_power_sum_on_nonzero (s a b) (s a b).toFinset
      (by intro x hx; exact hx) (4+n) (by omega)]
    rw [←htrace a b (4+n),show 4+n=n+4 by omega,hzero]
    simp [evalBi]
  have hcount := distinct_shifted_moments_zero S (fun x:K=>x)
    (fun _ _ _ _ he=>he) (fun x hx=>(Finset.mem_erase.mp hx).1)
    (fun x=>((s a b).count x:K)) 4 hm
  apply hz a b
  intro x hx
  by_contra hne
  have hS : x∈S := Finset.mem_erase.mpr ⟨hne,Multiset.mem_toFinset.mpr hx⟩
  exact (Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr hx)) (hcount x hS)

/-- Mapping a scalar multiple when coefficients change along any field or
polynomial ring homomorphism. -/
theorem matrix_map_hom_smul {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A→+*B) (c : A) (M : Matrix I I A) :
    f.mapMatrix (c • M)=f c • f.mapMatrix M := by
  ext i j
  simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

/-- Field extension of the literal polynomial identity, not only of
pointwise truth at embedded base-field coordinates. -/
theorem affine_pencil_nilpotent_field (Z P R : Matrix I I K)
    (h : ∀ a b : K,let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0) :
    ∀ a b : K,(Z+a • P+b • R)^(Fintype.card I)=0 := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  have hpoly := universal_pencil_poly_eq Z P R h
  have hL : ∀ a b : L,let H:=Z.map φ+a • P.map φ+b • R.map φ
      (2:L) • H^4+H*H*P.map φ+(2*a) • (H*H*R.map φ)+H*R.map φ=0 := by
    intro a b
    let ev : BiPoly K→+*L := MvPolynomial.eval₂Hom φ (gridPoint a b)
    have hH : ev.mapMatrix (polyPencil Z P R)=Z.map φ+a • P.map φ+b • R.map φ := by
      ext i j
      simp [ev,polyPencil,gridPoint,Matrix.add_apply,Matrix.smul_apply,
        Matrix.map_apply,RingHom.mapMatrix_apply,smul_eq_mul,map_add,map_mul]
    have hP : ev.mapMatrix (P.map C)=P.map φ := by
      ext i j
      simp [ev,RingHom.mapMatrix_apply,Matrix.map_apply]
    have hR : ev.mapMatrix (R.map C)=R.map φ := by
      ext i j
      simp [ev,RingHom.mapMatrix_apply,Matrix.map_apply]
    have hX : ev (X 0 : BiPoly K)=a := by simp [ev,gridPoint]
    have hh := congrArg (ev.mapMatrix : PMat K I→+*Matrix I I L) hpoly
    simp only [map_add,map_mul,map_pow,map_zero,matrix_map_hom_smul,map_ofNat] at hh
    rw [hH,hP,hR,hX] at hh
    exact hh
  intro a b
  have h0 := affine_pencil_nilpotent_closed (Z.map φ) (P.map φ) (R.map φ) hL (φ a) (φ b)
  have hm : (φ.mapMatrix : Matrix I I K→+*Matrix I I L)
      (Z+a • P+b • R) = Z.map φ+φ a • P.map φ+φ b • R.map φ := by
    rw [map_add,map_add,matrix_map_hom_smul,matrix_map_hom_smul]
    rfl
  ext i j
  apply φ.injective
  have hh := congrArg (fun A : Matrix I I L=>A i j) h0
  rw [←hm,←map_pow] at hh
  simpa [RingHom.mapMatrix_apply,Matrix.map_apply,map_zero] using hh

/-- Homogenize the affine fourth nilpotence, including the t=0 boundary.
A univariate polynomial vanishes on the infinite set of nonzero scalars. -/
theorem homogeneous_pencil_fourth (Z P R : Matrix I I K)
    (h : ∀ a b : K,(Z+a • P+b • R)^4=0) :
    ∀ t a b : K,(t • Z+a • P+b • R)^4=0 := by
  have hn (t a b : K) (ht:t≠0) : (t • Z+a • P+b • R)^4=0 := by
    have he : t • Z+a • P+b • R=t • (Z+(a/t) • P+(b/t) • R) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,
        mul_comm t (a/t),div_mul_cancel₀ _ ht,mul_comm t (b/t),div_mul_cancel₀ _ ht]
    rw [he,smul_pow,h,smul_zero]
  intro t a b
  by_cases ht : t=0
  · subst t
    let M : Matrix I I (Polynomial K) :=
      (Polynomial.X : Polynomial K) • Z.map Polynomial.C +
        Polynomial.C a • P.map Polynomial.C +
        Polynomial.C b • R.map Polynomial.C
    have heval (u : K) :
        (Polynomial.evalRingHom u).mapMatrix M=u • Z+a • P+b • R := by
      ext i j
      simp [M,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
      exact mul_comm _ _
    letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
    have hM : M^4=0 := by
      apply Matrix.ext
      intro i j
      change (M^4) i j=0
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_univ.diff (Set.finite_singleton (0:K))).mono
      intro u hu
      have hne : u≠0 := by simpa using hu.2
      have hh := hn u a b hne
      change (Polynomial.evalRingHom u) ((M^4) i j)=0
      change ((Polynomial.evalRingHom u).mapMatrix (M^4)) i j=0
      rw [map_pow,heval,hh]
      rfl
    have hh := congrArg (fun N : Matrix I I (Polynomial K)=>(Polynomial.evalRingHom 0).mapMatrix N) hM
    simpa only [map_pow,heval,map_zero] using hh
  · exact hn t a b ht

/-- Final analytic bridge for arbitrary native endomorphisms in dimension
four, transported through the actual finite basis. -/
theorem half_root_full_pencil_nilpotent {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (Z P R : Module.End K W) (hd : Module.finrank K W=4)
    (h : ∀ a b : K,let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0) :
    ∀ t a b : K,(t • Z+a • P+b • R)^4=0 := by
  let B:=Module.finBasis K W
  let e:=LinearMap.toMatrixAlgEquiv B
  have hm : ∀ a b : K,let H:=e Z+a • e P+b • e R
      (2:K) • H^4+H*H*e P+(2*a) • (H*H*e R)+H*e R=0 := by
    intro a b
    simpa only [map_add,map_mul,map_pow,map_smul,map_zero] using congrArg e (h a b)
  have hAf (a b : K) : (e Z+a • e P+b • e R)^4=0 := by
    have hh := affine_pencil_nilpotent_field (e Z) (e P) (e R) hm a b
    simpa [hd] using hh
  have hhom := homogeneous_pencil_fourth (e Z) (e P) (e R) hAf
  intro t a b
  apply e.injective
  simpa only [map_add,map_mul,map_pow,map_smul,map_zero] using hhom t a b

-- #print axioms matrix_spectral_trace_data
-- #print axioms affine_pencil_nilpotent_closed
-- #print axioms affine_pencil_nilpotent_field
-- #print axioms homogeneous_pencil_fourth
-- #print axioms half_root_full_pencil_nilpotent
end
end RankFiveHalfRoot
