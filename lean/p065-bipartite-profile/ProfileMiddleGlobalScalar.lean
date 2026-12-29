import ProfileMiddleGlobalBounds

namespace SparsePartition.RealPower
noncomputable section
set_option exponentiation.threshold 350

lemma inter_pair_deriv_positive :
    0 < middlePairD (1/2) (9/4) (41/2000) := by
  have hr : (332773/26773:ℝ)^(5/4:ℝ)<959/41 := by
    simpa using (interPowStrictUpper (a:=(332773/26773:ℝ)) (b:=(959/41:ℝ))
      (n:=5) (d:=4) (by norm_num) (by norm_num) (by omega) (by norm_num))
  have hrlog := (Real.rpow_lt_iff_lt_log
    (show 0<(332773/26773:ℝ) by norm_num) (show 0<(959/41:ℝ) by norm_num)).mp hr
  let t : ℝ := 959/41
  have ht : (1/2-41/2000:ℝ)/(41/2000)=t := by norm_num [t]
  have ht0 : 0<t := by norm_num [t]
  have hlogR : Real.log (332773/26773:ℝ)=Real.log t+Real.log (t+2)-Real.log (2*t+1) := by
    rw [show (332773/26773:ℝ)=t*(t+2)/(2*t+1) by norm_num [t]]
    rw [Real.log_div (mul_ne_zero ht0.ne' (by positivity : (t+2:ℝ)≠0))
      (by positivity : (2*t+1:ℝ)≠0),Real.log_mul ht0.ne' (by positivity)]
  refine (middlePair_sign (h:=1/2) (p:=9/4) (x:=41/2000)
    (by norm_num) (by norm_num) (by norm_num)).2.mpr ?_
  rw [ht]
  change (5/4:ℝ)*Real.log (332773/26773) < Real.log t at hrlog
  rw [hlogR] at hrlog
  unfold middleLog
  linarith only [hrlog]

lemma inter_pair_low_slabs {x : ℝ} (hx : 0 ≤ x) (hx0 : x ≤ 41/2000) :
    998/1000 ≤ interPair (9/4) x := by
  by_cases h0 : x ≤ (41/8000:ℝ)
  · have hA : (0/1:ℝ) ≤ interF (9/4) (0/1:ℝ) := by
      unfold interF
      simpa using (interPowLower (n:=9) (d:=4)
        (a:=interBase (0/1:ℝ)) (b:=(0/1:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    have hB : (12497/12500:ℝ) ≤ interF (9/4) (1/2-(41/8000:ℝ)) := by
      unfold interF
      simpa using (interPowLower (n:=9) (d:=4)
        (a:=interBase (1/2-(41/8000:ℝ))) (b:=(12497/12500:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    have H := interSlab_lower (x:=x) (by norm_num : (0:ℝ)≤9/4)
      (by norm_num : 0≤(0/1:ℝ)) (by linarith : (0/1:ℝ)≤x)
      (by linarith : x≤(41/8000:ℝ)) (by norm_num : (41/8000:ℝ)≤1/4) hA hB
    linarith only [H]
  by_cases h1 : x ≤ (41/4000:ℝ)
  · have hA : (3/20000:ℝ) ≤ interF (9/4) (41/8000:ℝ) := by
      unfold interF
      simpa using (interPowLower (n:=9) (d:=4)
        (a:=interBase (41/8000:ℝ)) (b:=(3/20000:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    have hB : (19981/20000:ℝ) ≤ interF (9/4) (1/2-(41/4000:ℝ)) := by
      unfold interF
      simpa using (interPowLower (n:=9) (d:=4)
        (a:=interBase (1/2-(41/4000:ℝ))) (b:=(19981/20000:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    have H := interSlab_lower (x:=x) (by norm_num : (0:ℝ)≤9/4)
      (by norm_num : 0≤(41/8000:ℝ)) (by linarith : (41/8000:ℝ)≤x)
      (by linarith : x≤(41/4000:ℝ)) (by norm_num : (41/4000:ℝ)≤1/4) hA hB
    linarith only [H]
  by_cases h2 : x ≤ (123/8000:ℝ)
  · have hA : (73/100000:ℝ) ≤ interF (9/4) (41/4000:ℝ) := by
      unfold interF
      simpa using (interPowLower (n:=9) (d:=4)
        (a:=interBase (41/4000:ℝ)) (b:=(73/100000:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    have hB : (99787/100000:ℝ) ≤ interF (9/4) (1/2-(123/8000:ℝ)) := by
      unfold interF
      simpa using (interPowLower (n:=9) (d:=4)
        (a:=interBase (1/2-(123/8000:ℝ))) (b:=(99787/100000:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    have H := interSlab_lower (x:=x) (by norm_num : (0:ℝ)≤9/4)
      (by norm_num : 0≤(41/4000:ℝ)) (by linarith : (41/4000:ℝ)≤x)
      (by linarith : x≤(123/8000:ℝ)) (by norm_num : (123/8000:ℝ)≤1/4) hA hB
    linarith only [H]
  have hA : (181/100000:ℝ) ≤ interF (9/4) (123/8000:ℝ) := by
    unfold interF
    simpa using (interPowLower (n:=9) (d:=4)
      (a:=interBase (123/8000:ℝ)) (b:=(181/100000:ℝ))
      (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  have hB : (49811/50000:ℝ) ≤ interF (9/4) (1/2-(41/2000:ℝ)) := by
    unfold interF
    simpa using (interPowLower (n:=9) (d:=4)
      (a:=interBase (1/2-(41/2000:ℝ))) (b:=(49811/50000:ℝ))
      (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  have H := interSlab_lower (x:=x) (by norm_num : (0:ℝ)≤9/4)
    (by norm_num : 0≤(123/8000:ℝ)) (by linarith : (123/8000:ℝ)≤x)
    (by linarith : x≤(41/2000:ℝ)) (by norm_num : (41/2000:ℝ)≤1/4) hA hB
  linarith only [H]

lemma inter_pair_low {p x : ℝ} (hp : 2 ≤ p) (hp1 : p ≤ 9/4)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) : 998/1000 ≤ interPair p x := by
  have H := interPair_antitone_exponent (by linarith : 0 ≤ p) hp1 hx hx1
  apply le_trans ?_ H
  by_cases h : x ≤ 41/2000
  · exact inter_pair_low_slabs hx h
  have ha := inter_pair_low_slabs (x:=41/2000) (by norm_num) le_rfl
  exact ha.trans (interPair_after_increasing (p:=9/4) (by norm_num) (by norm_num)
    (le_of_lt (lt_of_not_ge h)) hx1 inter_pair_deriv_positive.le)

lemma inter_cut_low {p : ℝ} (hp : 2 ≤ p) :
    interCut p (5233/10000) ≤ 9957/10000 := by
  apply (interCut_antitone (p:=2) (q:=p) (r:=5233/10000) (by norm_num) hp (by norm_num)
    (by norm_num)).trans
  unfold interCut interF interBase g
  apply max_le <;> norm_num [Real.rpow_two]

lemma inter_pair_middle {p x : ℝ} (hp : 2 ≤ p) (hp1 : p ≤ 5/2)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) : 974/1000 ≤ interPair p x := by
  have hbase : (487/1000:ℝ) ≤ (3/4:ℝ)^(5/2:ℝ) := by
    simpa using (interPowLower (a:=(3/4:ℝ)) (b:=(487/1000:ℝ))
      (n:=5) (d:=2) (by norm_num) (by norm_num) (by omega) (by norm_num))
  have H := interPair_high_lower (p:=5/2) le_rfl hx hx1
  have H' := interPair_antitone_exponent (by linarith : 0 ≤ p) hp1 hx hx1
  linarith only [hbase,H,H']

lemma inter_cut_middle {p : ℝ} (hp : 9/4 ≤ p) :
    interCut p (558/1000) ≤ 971/1000 := by
  apply (interCut_antitone (p:=9/4) (q:=p) (r:=558/1000) (by norm_num) hp (by norm_num)
    (by norm_num)).trans
  unfold interCut
  apply max_le
  · unfold interF
    simpa using (interPowUpper (a:=interBase (558/1000)) (b:=(971/1000:ℝ))
      (n:=9) (d:=4) (by norm_num [interBase,g]) (by norm_num) (by omega)
      (by norm_num [interBase,g]))
  · have H : interF (9/4) ((558/1000:ℝ)/3) ≤ 971/3000 := by
      unfold interF
      simpa using (interPowUpper (a:=interBase ((558/1000:ℝ)/3)) (b:=(971/3000:ℝ))
        (n:=9) (d:=4) (by norm_num [interBase,g]) (by norm_num) (by omega)
        (by norm_num [interBase,g]))
    linarith only [H]

lemma inter_high_cut_exists {p : ℝ} (hp : 5/2 ≤ p) (hp3 : p ≤ 3) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ 1 ∧ interCut p r ≤ (499/500)*(2*(3/4:ℝ)^p) := by
  by_cases h0 : p ≤ (276/100:ℝ)
  · refine ⟨(5961/10000:ℝ),by norm_num,by norm_num,?_⟩
    apply interCut_relative (lo:=(250/100:ℝ)) (hi:=(276/100:ℝ))
      (by linarith) (by linarith)
      (by norm_num [interBase,g]) (by norm_num [interBase,g])
      (by norm_num [interBase,g])
    · simpa using (interPowUpper (n:=250) (d:=100)
        (a:=interBase ((5961/10000:ℝ)/3)/(3/4)) (b:=(499/750:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    · simpa using (interPowUpper (n:=276) (d:=100)
        (a:=interBase (5961/10000:ℝ)/(3/4)) (b:=(499/250:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  by_cases h1 : p ≤ (288/100:ℝ)
  · refine ⟨(6084/10000:ℝ),by norm_num,by norm_num,?_⟩
    apply interCut_relative (lo:=(276/100:ℝ)) (hi:=(288/100:ℝ))
      (by linarith) (by linarith)
      (by norm_num [interBase,g]) (by norm_num [interBase,g])
      (by norm_num [interBase,g])
    · simpa using (interPowUpper (n:=276) (d:=100)
        (a:=interBase ((6084/10000:ℝ)/3)/(3/4)) (b:=(499/750:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    · simpa using (interPowUpper (n:=288) (d:=100)
        (a:=interBase (6084/10000:ℝ)/(3/4)) (b:=(499/250:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  by_cases h2 : p ≤ (294/100:ℝ)
  · refine ⟨(6136/10000:ℝ),by norm_num,by norm_num,?_⟩
    apply interCut_relative (lo:=(288/100:ℝ)) (hi:=(294/100:ℝ))
      (by linarith) (by linarith)
      (by norm_num [interBase,g]) (by norm_num [interBase,g])
      (by norm_num [interBase,g])
    · simpa using (interPowUpper (n:=288) (d:=100)
        (a:=interBase ((6136/10000:ℝ)/3)/(3/4)) (b:=(499/750:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    · simpa using (interPowUpper (n:=294) (d:=100)
        (a:=interBase (6136/10000:ℝ)/(3/4)) (b:=(499/250:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  by_cases h3 : p ≤ (297/100:ℝ)
  · refine ⟨(6160/10000:ℝ),by norm_num,by norm_num,?_⟩
    apply interCut_relative (lo:=(294/100:ℝ)) (hi:=(297/100:ℝ))
      (by linarith) (by linarith)
      (by norm_num [interBase,g]) (by norm_num [interBase,g])
      (by norm_num [interBase,g])
    · simpa using (interPowUpper (n:=294) (d:=100)
        (a:=interBase ((6160/10000:ℝ)/3)/(3/4)) (b:=(499/750:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    · simpa using (interPowUpper (n:=297) (d:=100)
        (a:=interBase (6160/10000:ℝ)/(3/4)) (b:=(499/250:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  by_cases h4 : p ≤ (299/100:ℝ)
  · refine ⟨(6174/10000:ℝ),by norm_num,by norm_num,?_⟩
    apply interCut_relative (lo:=(297/100:ℝ)) (hi:=(299/100:ℝ))
      (by linarith) (by linarith)
      (by norm_num [interBase,g]) (by norm_num [interBase,g])
      (by norm_num [interBase,g])
    · simpa using (interPowUpper (n:=297) (d:=100)
        (a:=interBase ((6174/10000:ℝ)/3)/(3/4)) (b:=(499/750:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
    · simpa using (interPowUpper (n:=299) (d:=100)
        (a:=interBase (6174/10000:ℝ)/(3/4)) (b:=(499/250:ℝ))
        (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  refine ⟨(6181/10000:ℝ),by norm_num,by norm_num,?_⟩
  apply interCut_relative (lo:=(299/100:ℝ)) (hi:=(300/100:ℝ))
    (by linarith) (by linarith)
    (by norm_num [interBase,g]) (by norm_num [interBase,g])
    (by norm_num [interBase,g])
  · simpa using (interPowUpper (n:=299) (d:=100)
      (a:=interBase ((6181/10000:ℝ)/3)/(3/4)) (b:=(499/750:ℝ))
      (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))
  · simpa using (interPowUpper (n:=300) (d:=100)
      (a:=interBase (6181/10000:ℝ)/(3/4)) (b:=(499/250:ℝ))
      (by norm_num [interBase,g]) (by norm_num) (by omega) (by norm_num [interBase,g]))

theorem inter_uniform_gap {p x : ℝ} (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ 1 ∧ interCut p r+1/600 < interPair p x := by
  by_cases h : p ≤ 9/4
  · refine ⟨5233/10000,by norm_num,by norm_num,?_⟩
    linarith only [inter_cut_low hp,inter_pair_low hp h hx hx1]
  by_cases h' : p ≤ 5/2
  · refine ⟨558/1000,by norm_num,by norm_num,?_⟩
    linarith only [inter_cut_middle (p:=p) (by linarith),inter_pair_middle hp h' hx hx1]
  obtain ⟨r,hr,hr1,hcut⟩ := inter_high_cut_exists (by linarith) hp3
  refine ⟨r,hr,hr1,?_⟩
  have hPair := interPair_high_lower (by linarith : 5/2≤p) hx hx1
  have hbase := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<3/4)
    (by norm_num : (3/4:ℝ)≤1) hp3
  have hc : (27/32:ℝ) ≤ 2*(3/4:ℝ)^p := by
    have H : (3/4:ℝ)^(3:ℝ)=27/64 := by
      rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
      norm_num
    linarith only [hbase,H]
  linarith only [hPair,hcut,hc]

#print axioms inter_pair_deriv_positive
#print axioms inter_pair_low
#print axioms inter_high_cut_exists
#print axioms inter_uniform_gap
end
end SparsePartition.RealPower
