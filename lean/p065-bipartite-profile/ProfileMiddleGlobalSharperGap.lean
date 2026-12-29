import ProfileMiddleGlobalWideRatio

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- The existing exact Mathlib Bernoulli inequality, already
available through the accepted PhaseSupport imports. -/
lemma interBernoulli_ninefourth {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1-(9/4:ℝ)*(1-z) ≤ z^(9/4:ℝ) := by
  have h := one_add_mul_self_le_rpow_one_add (s:=z-1) (p:=(9/4:ℝ))
    (by linarith) (by norm_num)
  rw [show 1+(z-1)=z by ring] at h
  convert h using 1
  ring

lemma inter_pair_low_tighter {p x : ℝ} (hp : 2 ≤ p) (hp1 : p ≤ 9/4)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) : (999/1000:ℝ) ≤ interPair p x := by
  have HM : interPair (9/4) x ≤ interPair p x :=
    interPair_antitone_exponent (by linarith) hp1 hx hx1
  suffices HH : (999/1000:ℝ) ≤ interPair (9/4) x by exact HH.trans HM
  have small_bound (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 41/2000) :
      (999/1000:ℝ) ≤ interPair (9/4) y := by
    have he : interBase (1/2-y)=1-4*y^2 := by unfold interBase g; ring
    have hb : 0 ≤ 1-4*y^2 := by nlinarith only [sq_nonneg y,hy1,mul_nonneg hy (show 0 ≤ 1/2-y by linarith)]
    have Hbern := interBernoulli_ninefourth hb (by nlinarith only [sq_nonneg y])
    have hright : 1-9*y^2 ≤ interF (9/4) (1/2-y) := by
      unfold interF
      rw [he]
      convert Hbern using 1
      ring
    unfold interPair
    by_cases H : y ≤ 1/100
    · have hB : 0 ≤ interF (9/4) y := Real.rpow_nonneg (interBase_bounds hy (by linarith)).1 _
      have hsq := mul_le_mul_of_nonneg_left H hy
      nlinarith only [hright,hB,H,hsq]
    · have hy0 : 0 < y := by linarith
      have hB : (1959/500:ℝ)*y ≤ interBase y := by
        unfold interBase g
        have hh := mul_le_mul_of_nonneg_left hy1 hy
        nlinarith only [hh]
      have hpower : (34/5:ℝ) ≤ ((1959/500:ℝ)^9/100)^(1/4:ℝ) := by
        simpa using interPowLower (a:=((1959/500:ℝ)^9/100)) (b:=(34/5:ℝ)) (n:=1) (d:=4)
          (by norm_num) (by norm_num) (by omega) (by norm_num)
      have hpw : (34/5:ℝ) ≤ (1959/500:ℝ)^(9/4:ℝ)*(1/100:ℝ)^(1/4:ℝ) := by
        have h : ((1959/500:ℝ)^9/100)^(1/4:ℝ) =
            (1959/500:ℝ)^(9/4:ℝ)*(1/100:ℝ)^(1/4:ℝ) := by
          rw [div_eq_mul_inv,Real.mul_rpow (by norm_num) (by norm_num),
             ←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1959/500) 9 (1/4),
             show ((9:ℕ):ℝ)*(1/4)=9/4 by norm_num,show (100:ℝ)⁻¹=1/100 by norm_num]
        rwa [h] at hpower
      have hmono := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/100)
        (show (1/100:ℝ) ≤ y by linarith) (by norm_num : (0:ℝ) ≤ 1/4)
      have hs : (34/5:ℝ) ≤ (1959/500:ℝ)^(9/4:ℝ)*y^(1/4:ℝ) :=
        hpw.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
      have hs2 := mul_le_mul_of_nonneg_right hs (show 0 ≤ y^2 by positivity)
      have hF : (1959/500:ℝ)^(9/4:ℝ)*y^(1/4:ℝ)*y^2 ≤ interF (9/4) y := by
        unfold interF
        calc
          _ = ((1959/500:ℝ)*y)^(9/4:ℝ) := by
            rw [Real.mul_rpow (by norm_num) hy,←Real.rpow_two y, mul_assoc,
               ←Real.rpow_add hy0,show (1/4:ℝ)+2=9/4 by norm_num]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) hB (by norm_num)
      have hleft := hs2.trans hF
      have hsq := mul_le_mul_of_nonneg_left hy1 hy
      nlinarith only [hleft,hright,hy1,hsq]
  by_cases H : x ≤ 41/2000
  · exact small_bound x hx H
  · exact (small_bound (41/2000) (by norm_num) le_rfl).trans
      (interPair_after_increasing (by norm_num) (by norm_num)
        (by linarith) hx1 inter_pair_deriv_positive.le)

/-- Genuine stronger uniform real gap 1/400 over the full interval. -/
theorem inter_uniform_gap_tighter {p x : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ 1 ∧ interCut p r+1/400 < interPair p x := by
  by_cases H : p ≤ 9/4
  · refine ⟨5233/10000,by norm_num,by norm_num,?_⟩
    have hpair := inter_pair_low_tighter hp H hx hx1
    have hcut := inter_cut_low hp
    linarith only [hpair,hcut]
  by_cases H' : p ≤ 5/2
  · refine ⟨558/1000,by norm_num,by norm_num,?_⟩
    have hpair := inter_pair_middle (by linarith : 2 ≤ p) H' hx hx1
    have hcut := inter_cut_middle (by linarith : 9/4 ≤ p)
    linarith only [hpair,hcut]
  exact inter_high_gap_tighter (by linarith) hp3 hx hx1

#print axioms interBernoulli_ninefourth
#print axioms inter_pair_low_tighter
#print axioms inter_uniform_gap_tighter
end
end SparsePartition.RealPower
