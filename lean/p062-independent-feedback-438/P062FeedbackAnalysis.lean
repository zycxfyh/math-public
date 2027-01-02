import P062FeedbackRamsey
import WildRamseyRecurrenceLimit

/-! Exact polynomial recurrence to the original pointwise limit.
Uses actual old exponential_R and adjacent_original, not its linear recurrence lemma. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical Filter Topology
open WildRamseyTwoLayer WildRamseyOriginalDensity WildRamseyRecurrenceLimit
noncomputable section
universe v
variable {Y : Type v} [Fintype Y] [DecidableEq Y]

def polynomial_comparison_goal : Prop :=
  ∀ (G : SimpleGraph Y) (S : Finset Y),
    S.Nonempty → independentOn G S →
    (G.induce {y : Y | y ∉ S}).IsAcyclic →
    2 ≤ Fintype.card {y : Y // y ∉ S} →
    Nonbipartite G → MatchingImmune G →
    ∀ n, R G (n+1) ≤
      comparisonC S.card (Fintype.card {y : Y // y ∉ S}) *
      (n+2)^S.card * W G (n+1)

def polynomial_defect_goal : Prop :=
  ∀ (G : SimpleGraph Y) (S : Finset Y),
    S.Nonempty → independentOn G S →
    (G.induce {y : Y | y ∉ S}).IsAcyclic →
    2 ≤ Fintype.card {y : Y // y ∉ S} →
    Nonbipartite G → MatchingImmune G →
    ∀ n, 0 ≤ 1-B G (n+1)/A G (n+1) ∧
      1-B G (n+1)/A G (n+1) ≤
        (Real.log (comparisonC S.card (Fintype.card {y : Y // y ∉ S}) : ℝ) +
          (S.card : ℝ)*Real.log ((n+2 : ℕ) : ℝ)) /
        (((n+1 : ℕ) : ℝ)*Real.log 2)

def original_pointwise_goal : Prop :=
  ∀ (G : SimpleGraph Y) (S : Finset Y),
    S.Nonempty → independentOn G S →
    (G.induce {y : Y | y ∉ S}).IsAcyclic →
    2 ≤ Fintype.card {y : Y // y ∉ S} →
    Nonbipartite G → MatchingImmune G →
    Tendsto (fun n => Real.log (W G (n+1) : ℝ) /
      Real.log (R G (n+1) : ℝ)) atTop (𝓝 1)

theorem recurrenceN_le (q s f r : ℕ) (hq : 2 ≤ q) (hs : 0 < s) (hr : 0 < r) :
    recurrenceN q s f r ≤ comparisonC s f*q^s*r := by
  let d := f-1
  have hqs : q ≤ q^s := by
    calc
      q = q^1 := by simp
      _ ≤ q^s := Nat.pow_le_pow_right (by omega) hs
  have hmain : (4*q)^s*d*(r-1) ≤ 4^s*d*q^s*r := by
    calc
      _ ≤ (4*q)^s*d*r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = _ := by rw [mul_pow]; ac_rfl
  have hadd : 4*s*q+2 ≤ (4*s+1)*q^s*r := by
    calc
      _ ≤ (4*s+1)*q := by rw [Nat.add_mul,Nat.one_mul]; omega
      _ ≤ (4*s+1)*q^s := Nat.mul_le_mul_left _ hqs
      _ ≤ (4*s+1)*q^s*r := by
        have h := Nat.mul_le_mul_left ((4*s+1)*q^s) (show 1 ≤ r by omega)
        simpa only [Nat.mul_one] using h
  calc
    recurrenceN q s f r = (4*q)^s*d*(r-1)+(4*s*q+2) := by
      simp [recurrenceN,d,Nat.add_assoc]
    _ ≤ 4^s*d*q^s*r+(4*s+1)*q^s*r := Nat.add_le_add hmain hadd
    _ = comparisonC s f*q^s*r := by
      unfold comparisonC
      change 4^s*d*q^s*r+(4*s+1)*q^s*r = (4^s*d+4*s+1)*q^s*r
      rw [show 4^s*d+4*s+1 = 4^s*d+(4*s+1) by omega]
      ring

theorem polynomial_comparison : polynomial_comparison_goal (Y := Y) := by
  intro G S hSne hSind ha hf hn hi n
  have hs : 0 < S.card := Finset.card_pos.mpr hSne
  have hr : 0 < R G n := (by have h := R_ge_two G hn n; omega)
  calc
    _ ≤ recurrenceN (n+2) S.card (Fintype.card {y : Y // y ∉ S}) (R G n) :=
      ordinary_recurrence G S hSne hSind ha hf hn n
    _ ≤ comparisonC S.card (Fintype.card {y : Y // y ∉ S}) *
      (n+2)^S.card * R G n := recurrenceN_le _ _ _ _ (by omega) hs hr
    _ ≤ _ := Nat.mul_le_mul_left _ (adjacent_original G hn hi n)

theorem polynomial_defect : polynomial_defect_goal (Y := Y) := by
  intro G S hSne hSind ha hf hn hi n
  let C := comparisonC S.card (Fintype.card {y : Y // y ∉ S})
  let q := n+2
  let s := S.card
  have hCp : 0 < C := by dsimp [C,comparisonC]; omega
  have hqp : 0 < q := by dsimp [q]; omega
  have hA := A_positive G hn (n+1)
  have hupper := (AB_sandwich G hn hi).2 n
  refine ⟨sub_nonneg.mpr ((div_le_one hA).mpr hupper),?_⟩
  have hW : 0 < W G (n+1) := by
    have h := adjacent_original G hn hi n
    have hr := R_ge_two G hn n
    omega
  have hR : 0 < R G (n+1) := by
    have hr := R_ge_two G hn (n+1)
    omega
  have hcomp := polynomial_comparison G S hSne hSind ha hf hn hi n
  change R G (n+1) ≤ C*q^s*W G (n+1) at hcomp
  have hcR : 0 < (C : ℝ) := by exact_mod_cast hCp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqp
  have hqpow : (q : ℝ)^s ≠ 0 := pow_ne_zero _ (ne_of_gt hqR)
  have hWR : 0 < (W G (n+1) : ℝ) := by exact_mod_cast hW
  have hcast : (R G (n+1) : ℝ) ≤ (C : ℝ)*(q : ℝ)^s*(W G (n+1) : ℝ) := by
    exact_mod_cast hcomp
  have hlog := Real.log_le_log (by exact_mod_cast hR : 0 < (R G (n+1) : ℝ)) hcast
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hcR) hqpow) (ne_of_gt hWR),
    Real.log_mul (ne_of_gt hcR) hqpow, Real.log_pow] at hlog
  have hdef : A G (n+1)-B G (n+1) ≤ Real.log (C : ℝ)+(s : ℝ)*Real.log (q : ℝ) := by
    unfold A B
    linarith
  have hnum : 0 ≤ Real.log (C : ℝ)+(s : ℝ)*Real.log (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (show 1 ≤ C by omega)
    have h2 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    exact add_nonneg (Real.log_nonneg h1) (mul_nonneg (by positivity) (Real.log_nonneg h2))
  have hbase : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlow := exponential_R G hn hi (n+1)
  have hlowR : (2 : ℝ)^(n+1) ≤ (R G (n+1) : ℝ) := by
    exact_mod_cast (show 2^(n+1) ≤ R G (n+1) by omega)
  have hloglow := Real.log_le_log (by positivity : 0 < (2 : ℝ)^(n+1)) hlowR
  rw [Real.log_pow] at hloglow
  have hdenle : (((n+1 : ℕ) : ℝ)*Real.log 2) ≤ A G (n+1) := by
    simpa [A] using hloglow
  have hden : 0 < (((n+1 : ℕ) : ℝ)*Real.log 2) := by positivity
  change 1-B G (n+1)/A G (n+1) ≤
    (Real.log (C : ℝ)+(s : ℝ)*Real.log (q : ℝ)) /
      (((n+1 : ℕ) : ℝ)*Real.log 2)
  calc
    _ = (A G (n+1)-B G (n+1))/A G (n+1) := by
      rw [sub_div,div_self (ne_of_gt hA)]
    _ ≤ (Real.log (C : ℝ)+(s : ℝ)*Real.log (q : ℝ))/A G (n+1) :=
      div_le_div_of_nonneg_right hdef hA.le
    _ ≤ _ := div_le_div_of_nonneg_left hnum hden hdenle

theorem original_pointwise : original_pointwise_goal (Y := Y) := by
  intro G S hSne hSind ha hf hn hi
  let C := comparisonC S.card (Fintype.card {y : Y // y ∉ S})
  let s : ℝ := S.card
  let K : ℝ := Real.log (C : ℝ)+s*Real.log 2
  have hnat0 : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop.2 (fun b => (eventually_ge_atTop b).mono (fun n hn => by omega))
  have hnat : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat0
  have hinv := tendsto_inv_atTop_zero.comp hnat
  have hconst : Tendsto (fun n : ℕ => K/((n+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hK : Tendsto (fun _ : ℕ => K) atTop (𝓝 K) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using hK.mul hinv
  have hlogR : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlog := hlogR.comp hnat
  have hscaled : Tendsto (fun n : ℕ => s*(Real.log ((n+1 : ℕ) : ℝ)/((n+1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
    simpa using hs.mul hlog
  have hbound : Tendsto (fun n : ℕ => (K+s*Real.log ((n+1 : ℕ) : ℝ))/
      (((n+1 : ℕ) : ℝ)*Real.log 2)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div,add_div,mul_div_assoc,add_zero,zero_div,Function.comp_apply]
      using (hconst.add hscaled).div_const (Real.log 2)
  have hdef : Tendsto (fun n => 1-B G (n+1)/A G (n+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall (fun n => (polynomial_defect G S hSne hSind ha hf hn hi n).1)
    · apply Eventually.of_forall
      intro n
      have hd := (polynomial_defect G S hSne hSind ha hf hn hi n).2
      change _ ≤ (Real.log (C : ℝ)+s*Real.log ((n+2 : ℕ) : ℝ))/
        (((n+1 : ℕ) : ℝ)*Real.log 2) at hd
      have hshift : ((n+2 : ℕ) : ℝ) ≤ 2*((n+1 : ℕ) : ℝ) := by
        exact_mod_cast (show n+2 ≤ 2*(n+1) by omega)
      have hlogshift := Real.log_le_log (by positivity : 0 < ((n+2 : ℕ) : ℝ)) hshift
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (ne_of_gt (by positivity : 0 < ((n+1 : ℕ) : ℝ)))] at hlogshift
      have hnum := mul_le_mul_of_nonneg_left hlogshift (show 0 ≤ s by dsimp [s]; positivity)
      have hden : 0 ≤ (((n+1 : ℕ) : ℝ)*Real.log 2) := by positivity
      refine hd.trans (div_le_div_of_nonneg_right ?_ hden)
      dsimp [K]
      rw [mul_add] at hnum
      linarith
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa [A,B] using h1.sub hdef

#print axioms recurrenceN_le
#print axioms polynomial_comparison
#print axioms polynomial_defect
#print axioms original_pointwise
end
end WildRamseyIndependentFeedbackSpec
