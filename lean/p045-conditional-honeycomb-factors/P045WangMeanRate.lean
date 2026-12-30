/- Wang Lemma 1.2's accounting to finite-radius/epsilon conditional mean
   lower bound. UNCOMPILED. All geometric/polyhedral/topological data are
   explicit inputs; no actual tiling or packing theorem is represented here. -/
import P045FiniteFactor
namespace P045
open scoped BigOperators

theorem size_lower_of_accounting (N area B R : ℝ)
    (ha : 0<area) (hR : 0<R) (hcut : 2*B/area≤R)
    (hN : |N-area*R^2|≤B*R) :
    (area/2)*R^2≤N := by
  have hmul := (div_le_iff₀ ha).mp hcut
  have hmul' := mul_le_mul_of_nonneg_right hmul hR.le
  have hh := (abs_le.mp hN).1
  nlinarith only [hmul',hh]

theorem sides_upper_of_accounting (N K X C R : ℝ)
    (hX : 0≤X) (h : |6*N-K-2*X|≤C*R) : K≤6*N+C*R := by
  have hh := (abs_le.mp h).1
  linarith only [hX,hh]

/-- Generic finite-radius average lower bound. Positive quadratic growth
    is essential to ensure actual division by a nonzero count. -/
theorem mean_rate_from_sum (L N E total R c C : ℝ)
    (hL : 0≤L) (hR : 0<R) (hc : 0<c) (hC : 0≤C)
    (hN : c*R^2≤N) (hE : E≤C*R)
    (hsum : L*N-L*E≤total) :
    L-L*(C/(c*R))≤total/N := by
  have hN0 : 0<N := lt_of_lt_of_le (by positivity) hN
  have hcR : 0<c*R := mul_pos hc hR
  have hratio : E/N≤C/(c*R) := by
    apply (div_le_div_iff₀ hN0 hcR).mpr
    calc
      E*(c*R)≤(C*R)*(c*R) := mul_le_mul_of_nonneg_right hE hcR.le
      _=C*(c*R^2) := by ring
      _≤C*N := mul_le_mul_of_nonneg_left hN hC
  have he : (E/N)*N=E := div_mul_cancel₀ _ hN0.ne'
  have hm : L-L*(E/N)≤total/N := by
    apply (le_div_iff₀ hN0).mpr
    calc
      (L-L*(E/N))*N = L*N-L*((E/N)*N) := by ring
      _ = L*N-L*E := by rw [he]
      _ ≤ total := hsum
  have hh := mul_le_mul_of_nonneg_left hratio hL
  linarith only [hh,hm]

/-- An actual finite patch satisfying Wang's two absolute accounting
    inequalities, with any valid finite scalar sum bound. -/
theorem mean_rate_from_accounting (L N K X total area B C R : ℝ)
    (hL : 0≤L) (ha : 0<area) (hR : 0<R) (hC : 0≤C)
    (hcut : 2*B/area≤R) (hX : 0≤X)
    (hN : |N-area*R^2|≤B*R)
    (hK : |6*N-K-2*X|≤C*R)
    (hfinite : ∀ E : ℝ,0≤E → K≤6*N+E → L*N-L*E≤total) :
    L-L*(C/((area/2)*R))≤total/N :=
  mean_rate_from_sum L N (C*R) total R (area/2) C hL hR
    (by linarith) hC (size_lower_of_accounting N area B R ha hR hcut hN)
    le_rfl (hfinite _ (mul_nonneg hC hR.le) (sides_upper_of_accounting N K X C R hX hK))

/-- Explicit epsilon lower condition on all sufficiently large real radii.
    This does not use a conditionally complete real-valued liminf with an
    unproved boundedness hypothesis. -/
theorem eventual_lower_of_rate (mean : ℝ→ℝ) (L c C R0 : ℝ)
    (hc : 0<c)
    (h : ∀ R : ℝ,R0≤R → 0<R → L-L*(C/(c*R))≤mean R) :
    ∀ ε : ℝ,0<ε → ∃ R1 : ℝ,∀ R : ℝ,R1≤R → L-ε≤mean R := by
  intro ε hε
  let R1 := max R0 (max 1 (L*C/(c*ε)))
  refine ⟨R1,?_⟩
  intro R hR
  have hh0 : R0≤R := (le_max_left _ _).trans hR
  have hhmax : max 1 (L*C/(c*ε))≤R := (le_max_right _ _).trans hR
  have hR0 : 0<R := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hhmax)
  have hcut : L*C/(c*ε)≤R := (le_max_right _ _).trans hhmax
  have hmul := (div_le_iff₀ (mul_pos hc hε)).mp hcut
  have herr : L*(C/(c*R))≤ε := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hc hR0)).mpr
    nlinarith only [hmul]
  linarith only [herr,h R hh0 hR0]

/-- A varying finite patch family with Wang's actual Eq.(1.4) accounting
    supplied as numerical hypotheses. Finite_bound is a consumer of a known
    scalar factor, not a new convex-geometry proposition. -/
theorem eventual_accounting_lower {I : ℝ→Type*} [∀ R : ℝ,Fintype (I R)]
    (L : ℝ) (hL : 0≤L) (k : ∀ R,I R→ℕ) (P : ∀ R,I R→ℝ)
    (X : ℝ→ℝ) (area B C R0 : ℝ) (ha : 0<area) (hC : 0≤C)
    (hX : ∀ R : ℝ,R0≤R → 0<R → 0≤X R)
    (hN : ∀ R : ℝ,R0≤R → 0<R →
      |(Fintype.card (I R):ℝ)-area*R^2|≤B*R)
    (hK : ∀ R : ℝ,R0≤R → 0<R →
      |6*(Fintype.card (I R):ℝ)-(∑ i : I R,(k R i:ℝ))-2*X R|≤C*R)
    (hfinite : ∀ R : ℝ,R0≤R → 0<R → ∀ E : ℝ,0≤E →
      (∑ i : I R,(k R i:ℝ))≤6*(Fintype.card (I R):ℝ)+E →
      L*(Fintype.card (I R):ℝ)-L*E≤∑ i : I R,P R i) :
    ∀ ε : ℝ,0<ε → ∃ R1 : ℝ,∀ R : ℝ,R1≤R →
      L-ε≤(∑ i : I R,P R i)/(Fintype.card (I R):ℝ) := by
  apply eventual_lower_of_rate
    (fun R=>(∑ i : I R,P R i)/(Fintype.card (I R):ℝ))
    L (area/2) C (max R0 (2*B/area)) (by linarith)
  intro R hR hR0
  have h0 : R0≤R := (le_max_left _ _).trans hR
  have hcut : 2*B/area≤R := (le_max_right _ _).trans hR
  exact mean_rate_from_accounting L (Fintype.card (I R):ℝ)
    (∑ i : I R,(k R i:ℝ)) (X R) (∑ i : I R,P R i)
    area B C R hL ha hR0 hC hcut (hX R h0 hR0)
    (hN R h0 hR0) (hK R h0 hR0) (hfinite R h0 hR0)

theorem factor0_original_epsilon {I : ℝ→Type*} [∀ R : ℝ,Fintype (I R)]
    (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (k : ∀ R,I R→ℕ) (P : ∀ R,I R→ℝ)
    (X : ℝ→ℝ) (area B C R0 : ℝ) (ha : 0<area) (hC : 0≤C)
    (hk : ∀ R i,3≤k R i)
    (hP : ∀ R i,2*Real.sqrt (A (k R i))≤P R i)
    (hX : ∀ R : ℝ,R0≤R → 0<R → 0≤X R)
    (hN : ∀ R : ℝ,R0≤R → 0<R →
      |(Fintype.card (I R):ℝ)-area*R^2|≤B*R)
    (hK : ∀ R : ℝ,R0≤R → 0<R →
      |6*(Fintype.card (I R):ℝ)-(∑ i : I R,(k R i:ℝ))-2*X R|≤C*R) :
    ∀ ε : ℝ,0<ε → ∃ R1 : ℝ,∀ R : ℝ,R1≤R →
      2*factor0*Real.sqrt (A 6)-ε≤(∑ i : I R,P R i)/(Fintype.card (I R):ℝ) :=
  eventual_accounting_lower (2*factor0*Real.sqrt (A 6))
    (mul_nonneg (mul_nonneg (by norm_num) factor0_pos.1) (Real.sqrt_nonneg _)) k P X area B C R0 ha hC
    hX hN hK (fun R _ _ E hE hs => finite_factor0 w A h (k R) (hk R) (P R) (hP R) E hE hs)

theorem factor1_original_epsilon {I : ℝ→Type*} [∀ R : ℝ,Fintype (I R)]
    (w : ℝ) (A : ℕ→ℝ) (h : Areas w A) (hcap : A 6≤9/8*w)
    (k : ∀ R,I R→ℕ) (P : ∀ R,I R→ℝ)
    (X : ℝ→ℝ) (area B C R0 : ℝ) (ha : 0<area) (hC : 0≤C)
    (hk : ∀ R i,3≤k R i)
    (hP : ∀ R i,2*Real.sqrt (A (k R i))≤P R i)
    (hX : ∀ R : ℝ,R0≤R → 0<R → 0≤X R)
    (hN : ∀ R : ℝ,R0≤R → 0<R →
      |(Fintype.card (I R):ℝ)-area*R^2|≤B*R)
    (hK : ∀ R : ℝ,R0≤R → 0<R →
      |6*(Fintype.card (I R):ℝ)-(∑ i : I R,(k R i:ℝ))-2*X R|≤C*R) :
    ∀ ε : ℝ,0<ε → ∃ R1 : ℝ,∀ R : ℝ,R1≤R →
      2*factor1*Real.sqrt (A 6)-ε≤(∑ i : I R,P R i)/(Fintype.card (I R):ℝ) :=
  eventual_accounting_lower (2*factor1*Real.sqrt (A 6))
    (mul_nonneg (mul_nonneg (by norm_num) factor1_pos.1) (Real.sqrt_nonneg _)) k P X area B C R0 ha hC
    hX hN hK (fun R _ _ E hE hs => finite_factor1 w A h hcap (k R) (hk R) (P R) (hP R) E hE hs)

#print axioms size_lower_of_accounting
#print axioms sides_upper_of_accounting
#print axioms mean_rate_from_sum
#print axioms mean_rate_from_accounting
#print axioms eventual_lower_of_rate
#print axioms eventual_accounting_lower
#print axioms factor0_original_epsilon
#print axioms factor1_original_epsilon
end P045
