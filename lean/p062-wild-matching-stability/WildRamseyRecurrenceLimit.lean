import WildRamseyOriginalDensity

namespace WildRamseyRecurrenceLimit
open Classical Filter Topology WildRamseyOriginalDensity WildRamseyTwoLayer
noncomputable section
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The doubled lower bound and W≤R already force exponential ordinary
    growth. At index n the positive colour count is n+1. -/
theorem exponential_R (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (n : ℕ) :
    2^n+1≤R H n := by
  induction n with
  | zero => simpa using R_ge_two H hn 0
  | succ n ih =>
    have hh := (doubled_original H hn hi n).trans (W_le_R H (n+1))
    rw [pow_succ]
    omega

/-- A same-colour ordinary recurrence gives a multiplicative comparison
    with the actual wild minimum. No hypothetical matching restriction. -/
theorem recurrence_comparison (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (d : ℕ) (hd : 0<d)
    (hrec : ∀ n,R H (n+1)≤(n+2)*d*(R H n-1)+2) (n : ℕ) :
    R H (n+1)≤((n+2)*d)*W H (n+1) := by
  let q := (n+2)*d
  have hq : 2≤q := by
    dsimp [q]
    calc
      2≤n+2 := by omega
      _=(n+2)*1 := by simp
      _≤(n+2)*d := Nat.mul_le_mul_left (n+2) (show 1≤d by omega)
  have hR := R_ge_two H hn n
  have hg := adjacent_original H hn hi n
  have hrec' : R H (n+1)≤q*(R H n-1)+2 := hrec n
  calc
    R H (n+1) ≤ q*(R H n-1)+2 := hrec'
    _ ≤ q*(R H n-1)+q := Nat.add_le_add_left hq _
    _ = q*R H n := by
      calc
        q*(R H n-1)+q = q*(R H n-1+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = q*R H n := congrArg (q * ·) (by omega)
    _ ≤ q*W H (n+1) := Nat.mul_le_mul_left q hg

/-- Exact relative log defect bound obtained from the recurrence and the
    already native exponential lower bound. -/
theorem recurrence_defect_bound (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (d : ℕ) (hd : 0<d)
    (hrec : ∀ n,R H (n+1)≤(n+2)*d*(R H n-1)+2) (n : ℕ) :
    0≤1-B H (n+1)/A H (n+1) ∧
      1-B H (n+1)/A H (n+1)≤
        (Real.log 2+Real.log (d:ℝ)+Real.log ((n+1:ℕ):ℝ))/
          (((n+1:ℕ):ℝ)*Real.log 2) := by
  have ha := A_positive H hn (n+1)
  have hhi := (AB_sandwich H hn hi).2 n
  refine ⟨sub_nonneg.mpr ((div_le_one ha).mpr hhi),?_⟩
  have hW : 0<W H (n+1) := by
    have h:=adjacent_original H hn hi n
    have hh:=R_ge_two H hn n
    omega
  have hR : 0<R H (n+1) := by have h:=R_ge_two H hn (n+1);omega
  have hcomp := recurrence_comparison H hn hi d hd hrec n
  have hcast : (R H (n+1):ℝ)≤((n+2:ℕ):ℝ)*(d:ℝ)*(W H (n+1):ℝ) := by
    exact_mod_cast hcomp
  have hlog := Real.log_le_log (by exact_mod_cast hR : 0<(R H (n+1):ℝ)) hcast
  rw [Real.log_mul (ne_of_gt (by positivity : 0<((n+2:ℕ):ℝ)*(d:ℝ)))
      (ne_of_gt (by exact_mod_cast hW : 0<(W H (n+1):ℝ))),
    Real.log_mul (ne_of_gt (by positivity : 0<((n+2:ℕ):ℝ)))
      (ne_of_gt (by exact_mod_cast hd : 0<(d:ℝ)))] at hlog
  have hbase : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlow := exponential_R H hn hi (n+1)
  have hlow' : (2:ℝ)^(n+1)≤(R H (n+1):ℝ) := by exact_mod_cast (show 2^(n+1)≤R H (n+1) by omega)
  have hloglow := Real.log_le_log (by positivity : 0<(2:ℝ)^(n+1)) hlow'
  rw [Real.log_pow] at hloglow
  have hshift : ((n+2:ℕ):ℝ)≤2*((n+1:ℕ):ℝ) := by exact_mod_cast (show n+2≤2*(n+1) by omega)
  have hlogshift := Real.log_le_log (by positivity : 0<((n+2:ℕ):ℝ)) hshift
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (ne_of_gt (by positivity : 0<((n+1:ℕ):ℝ)))] at hlogshift
  have hnum : 0≤Real.log 2+Real.log (d:ℝ)+Real.log ((n+1:ℕ):ℝ) := by
    have h1 : (1:ℝ)≤(d:ℝ) := by exact_mod_cast (show 1≤d by omega)
    have h2 : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast (show 1≤n+1 by omega)
    exact add_nonneg (add_nonneg hbase.le (Real.log_nonneg h1)) (Real.log_nonneg h2)
  have hden : 0<((n+1:ℕ):ℝ)*Real.log 2 := by positivity
  have hdef : A H (n+1)-B H (n+1)≤Real.log 2+Real.log (d:ℝ)+Real.log ((n+1:ℕ):ℝ) := by
    unfold A B
    linarith
  have hdenle : ((n+1:ℕ):ℝ)*Real.log 2≤A H (n+1) := hloglow
  calc
    1-B H (n+1)/A H (n+1) = (A H (n+1)-B H (n+1))/A H (n+1) := by
      rw [sub_div,div_self (ne_of_gt ha)]
    _ ≤ (Real.log 2+Real.log (d:ℝ)+Real.log ((n+1:ℕ):ℝ))/A H (n+1) :=
      div_le_div_of_nonneg_right hdef ha.le
    _ ≤ _ := div_le_div_of_nonneg_left hnum hden hdenle

theorem recurrence_pointwise (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (d : ℕ) (hd : 0<d)
    (hrec : ∀ n,R H (n+1)≤(n+2)*d*(R H n-1)+2) :
    Tendsto (fun n=>Real.log (W H (n+1):ℝ)/Real.log (R H (n+1):ℝ)) atTop (𝓝 1) := by
  let C : ℝ := Real.log 2+Real.log (d:ℝ)
  have hn' : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>by omega))
  have hnat : Tendsto (fun n : ℕ=>((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn'
  have hinv := tendsto_inv_atTop_zero.comp hnat
  have hconst : Tendsto (fun n : ℕ=>C/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℕ=>C) atTop (𝓝 C) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using hC.mul hinv
  have hlogdivR : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlogdiv := hlogdivR.comp hnat
  have hbound : Tendsto (fun n : ℕ=>(C+Real.log ((n+1:ℕ):ℝ))/
      (((n+1:ℕ):ℝ)*Real.log 2)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div,add_div,add_zero,zero_div,Function.comp_apply] using (hconst.add hlogdiv).div_const (Real.log 2)
  have hdef : Tendsto (fun n=>1-B H (n+1)/A H (n+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall (fun n=>(recurrence_defect_bound H hn hi d hd hrec n).1)
    · exact Eventually.of_forall (fun n=>(recurrence_defect_bound H hn hi d hd hrec n).2)
  have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa [A,B] using h1.sub hdef

#print axioms exponential_R
#print axioms recurrence_comparison
#print axioms recurrence_defect_bound
#print axioms recurrence_pointwise

end
end WildRamseyRecurrenceLimit
