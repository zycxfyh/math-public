import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace WildRamseyLogDensity
open Classical Filter Topology
noncomputable section

/-- A and B are the logs of ordinary and wild Ramsey host orders indexed
    by k=n+1. Defect uses k=n+2, so it compares to an actual previous
    positive color count. -/
def defect (A B : ℕ→ℝ) (n : ℕ) : ℝ := 1-B (n+1)/A (n+1)

def badIndices (A B : ℕ→ℝ) (ε : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n=>ε≤defect A B n)

theorem defect_nonneg {A B : ℕ→ℝ}
    (hA : ∀ n,0<A n) (hhi : ∀ n,B (n+1)≤A (n+1)) (n : ℕ) :
    0≤defect A B n := by
  unfold defect
  exact sub_nonneg.mpr ((div_le_one (hA (n+1))).2 (hhi n))

/-- Key sharper telescoping charge: log of the logarithmic Ramsey order.
    Uses the native log(x)≤x−1 inequality for positive x. -/
theorem defect_log_charge {A B : ℕ→ℝ}
    (hA : ∀ n,0<A n) (hlo : ∀ n,A n≤B (n+1)) (n : ℕ) :
    defect A B n≤Real.log (A (n+1))-Real.log (A n) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (hA n) (hA (n+1)))
  rw [Real.log_div (ne_of_gt (hA n)) (ne_of_gt (hA (n+1)))] at h
  have hq : A n/A (n+1)≤B (n+1)/A (n+1) :=
    div_le_div_of_nonneg_right (hlo n) (hA (n+1)).le
  unfold defect
  linarith

theorem telescoping_range (A : ℕ→ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (A (n+1)-A n) = A N-A 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem defect_sum_log_bound {A B : ℕ→ℝ}
    (hA : ∀ n,0<A n) (hlo : ∀ n,A n≤B (n+1)) (N : ℕ) :
    ∑ n ∈ Finset.range N, defect A B n ≤ Real.log (A N)-Real.log (A 0) := by
  rw [←telescoping_range (fun n=>Real.log (A n)) N]
  exact Finset.sum_le_sum (fun n _=>defect_log_charge hA hlo n)

theorem bad_count_log_bound {A B : ℕ→ℝ} (ε : ℝ) (hε : 0<ε)
    (hA : ∀ n,0<A n) (hlo : ∀ n,A n≤B (n+1)) (hhi : ∀ n,B (n+1)≤A (n+1))
    (N : ℕ) :
    ε*((badIndices A B ε N).card:ℝ)≤Real.log (A N)-Real.log (A 0) := by
  let S := badIndices A B ε N
  have hS : S⊆Finset.range N := fun n hn=>(Finset.mem_filter.mp hn).1
  have hfirst : ∑ n ∈ S,ε ≤ ∑ n ∈ S,defect A B n :=
    Finset.sum_le_sum (fun n hn=>(Finset.mem_filter.mp hn).2)
  have hsecond : ∑ n ∈ S,defect A B n ≤ ∑ n ∈ Finset.range N,defect A B n := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _=>defect_nonneg hA hhi n)
  have hh := le_trans (le_trans hfirst hsecond) (defect_sum_log_bound hA hlo N)
  simpa [S,mul_comm] using hh

/-- Sublinear growth of log A is sufficient for the actual exceptional-index
    density convergence. No smoothness or pointwise asymptotic conjecture. -/
theorem density_of_log_sublinear {A B : ℕ→ℝ} (ε : ℝ) (hε : 0<ε)
    (hA : ∀ n,0<A n) (hlo : ∀ n,A n≤B (n+1)) (hhi : ∀ n,B (n+1)≤A (n+1))
    (hsmall : Tendsto (fun N : ℕ=>(Real.log (A N)-Real.log (A 0))/(N:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ=>((badIndices A B ε N).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => ((Real.log (A N)-Real.log (A 0))/(N:ℝ))/ε) atTop (𝓝 0) := by
    simpa using hsmall.div_const ε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun N=>by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hNreal : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hbd : ((badIndices A B ε N).card:ℝ)≤(Real.log (A N)-Real.log (A 0))/ε :=
      (le_div_iff₀ hε).2 (by simpa [mul_comm] using bad_count_log_bound ε hε hA hlo hhi N)
    have hdiv := div_le_div_of_nonneg_right hbd hNreal.le
    simpa [div_div,mul_comm] using hdiv

/-- Polynomial growth of A already implies the log-sublinear hypothesis.
    Here A is log R, so the classical bound log R≤C(k+1)^2 is enough. -/
theorem log_sublinear_of_quadratic {A : ℕ→ℝ} {C : ℝ}
    (hC : 0<C) (hA : ∀ n,0<A n) (hmono : Monotone A)
    (hupper : ∀ n,A n≤C*((n+1 : ℕ):ℝ)^2) :
    Tendsto (fun N : ℕ=>(Real.log (A N)-Real.log (A 0))/(N:ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hlogdivR : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlogdiv : Tendsto (fun N : ℕ=>Real.log (N:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    hlogdivR.comp hnat
  let K : ℝ := Real.log C+2*Real.log 2-Real.log (A 0)
  have hconst : Tendsto (fun N : ℕ=>K/(N:ℝ)) atTop (𝓝 0) := by
    have hk : Tendsto (fun _ : ℕ=>K) atTop (𝓝 K) := tendsto_const_nhds
    simpa only [div_eq_mul_inv,mul_zero] using hk.mul hinv
  have htwice : Tendsto (fun N : ℕ=>2*(Real.log (N:ℝ)/(N:ℝ))) atTop (𝓝 0) := by
    have htwo : Tendsto (fun _ : ℕ=>(2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    simpa using htwo.mul hlogdiv
  have hbound : Tendsto (fun N : ℕ=>K/(N:ℝ)+2*(Real.log (N:ℝ)/(N:ℝ))) atTop (𝓝 0) := by
    simpa using hconst.add htwice
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Eventually.of_forall (fun N=>div_nonneg (sub_nonneg.mpr
      (Real.log_le_log (hA 0) (hmono (Nat.zero_le N)))) (Nat.cast_nonneg _))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hNr : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have h2N : ((N+1 : ℕ):ℝ)≤2*(N:ℝ) := by exact_mod_cast (show N+1≤2*N by omega)
    have hp : (0:ℝ)<((N+1 : ℕ):ℝ) := by positivity
    have hl := Real.log_le_log (hA N) (hupper N)
    rw [Real.log_mul (ne_of_gt hC) (ne_of_gt (by positivity : 0<((N+1 : ℕ):ℝ)^2)),Real.log_pow] at hl
    have hln := Real.log_le_log hp h2N
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (ne_of_gt hNr)] at hln
    have hh : Real.log (A N)-Real.log (A 0) ≤ K+2*Real.log (N:ℝ) := by
      dsimp [K]
      norm_num at hl hln
      push_cast at hln
      linarith
    have hz := div_le_div_of_nonneg_right hh hNr.le
    simpa only [add_div,mul_div_assoc] using hz

theorem density_of_quadratic {A B : ℕ→ℝ} {C : ℝ} (ε : ℝ) (hε : 0<ε)
    (hC : 0<C) (hA : ∀ n,0<A n) (hlo : ∀ n,A n≤B (n+1)) (hhi : ∀ n,B (n+1)≤A (n+1))
    (hupper : ∀ n,A n≤C*((n+1 : ℕ):ℝ)^2) :
    Tendsto (fun N : ℕ=>((badIndices A B ε N).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  have hmono : Monotone A := monotone_nat_of_le_succ (fun n=>le_trans (hlo n) (hhi n))
  exact density_of_log_sublinear ε hε hA hlo hhi (log_sublinear_of_quadratic hC hA hmono hupper)

/-- Nonvacuity controls: merely defining a log quotient with denominator
    zero or replacing W's lower comparison by zero does not prove stability. -/
theorem missing_comparison_fails :
    ¬defect (fun _=>1) (fun _=>0) 0≤Real.log (1:ℝ)-Real.log 1 := by
  norm_num [defect]
theorem zero_denominator_all_bad (N : ℕ) :
    badIndices (fun _=>0) (fun _=>0) 1 N=Finset.range N := by
  simp [badIndices,defect]

#print axioms missing_comparison_fails
#print axioms zero_denominator_all_bad
#print axioms defect_log_charge
#print axioms telescoping_range
#print axioms defect_sum_log_bound
#print axioms bad_count_log_bound
#print axioms density_of_log_sublinear
#print axioms log_sublinear_of_quadratic
#print axioms density_of_quadratic
end
end WildRamseyLogDensity
