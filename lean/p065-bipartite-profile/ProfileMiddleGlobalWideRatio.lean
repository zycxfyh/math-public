import ProfileMiddleGlobalScalar
import ProfilePhaseRatio

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- Wider actual phase domain. Prior phaseLog_* lemmas bound exp t
by 13/9, so those estimates cannot simply be invoked for p>=5/2. -/
lemma interAlpha_wide {p : ℝ} (hp : 5/2 ≤ p) :
    1 ≤ alphaSix p ∧ alphaSix p ≤ 8/5 := by
  have hp0 : 0 < p := by linarith
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [phase_alpha_exp,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonneg hlog.le hp0.le)
  · unfold alphaSix
    have hex : (1:ℝ)/p ≤ 2/5 := (div_le_iff₀ hp0).mpr (by linarith)
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) hex
    have hcut : (3:ℝ)^(2/5:ℝ) ≤ 8/5 := by
      simpa using interPowUpper (a:=(3:ℝ)) (b:=(8/5:ℝ)) (n:=2) (d:=5)
        (by norm_num) (by norm_num) (by omega) (by norm_num)
    exact H.trans hcut

lemma interPhaseRatio_pos {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 8/5) : 0 < outerRatio a := by
  unfold outerRatio
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (sq_pos_of_ne_zero (by linarith))

lemma interPhaseLog_eq {t : ℝ} (h : Real.exp t ≤ 8/5) :
    phaseLog t=Real.log (outerRatio (Real.exp t)) := by
  have hp := Real.exp_pos t
  have h3 : 0 < 3-Real.exp t := by linarith
  have h9 : 0 < 9-Real.exp t := by linarith
  unfold phaseLog outerRatio
  rw [Real.log_div (ne_of_gt (mul_pos (mul_pos (by norm_num) hp) h3))
    (ne_of_gt (sq_pos_of_ne_zero h9.ne')),
    Real.log_mul (ne_of_gt (mul_pos (by norm_num) hp)) h3.ne',
    Real.log_mul (by norm_num) hp.ne',Real.log_exp,Real.log_pow]
  ring

lemma interPhaseLog_deriv (t : ℝ) (h : Real.exp t ≤ 8/5) :
    HasDerivAt phaseLog (phaseLogD t) t := by
  have h3 : HasDerivAt (fun x=>3-Real.exp x) (-Real.exp t) t := by
    convert (Real.hasDerivAt_exp t).const_sub (3:ℝ) using 1 <;> simp
  have h9 : HasDerivAt (fun x=>9-Real.exp x) (-Real.exp t) t := by
    convert (Real.hasDerivAt_exp t).const_sub (9:ℝ) using 1 <;> simp
  have h3' := h3.log (show 3-Real.exp t≠0 by linarith)
  have h9' := h9.log (show 9-Real.exp t≠0 by linarith)
  convert (((hasDerivAt_const t (Real.log 32)).add (hasDerivAt_id t)).add h3').sub
    (h9'.const_mul (2:ℝ)) using 1
  · funext x
    rfl
  · unfold phaseLogD
    simp only [id_eq,zero_add,neg_div]
    ring

/-- Wider derivative decreasing lemma; actual cross-product inequality
uses only 1 <= exp s < exp t <= 8/5. -/
lemma interPhaseLogD_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : Real.exp t ≤ 8/5) :
    phaseLogD t < phaseLogD s := by
  let a := Real.exp s
  let b := Real.exp t
  have ha : 1 ≤ a := by dsimp [a]; simpa using Real.exp_le_exp.mpr hs
  have hab : a < b := Real.exp_lt_exp.mpr hst
  have hb : b ≤ 8/5 := ht
  have h3a : 0 < 3-a := by linarith
  have h3b : 0 < 3-b := by linarith
  have h9a : 0 < 9-a := by linarith
  have h9b : 0 < 9-b := by linarith
  have habmax : a*b ≤ (8/5:ℝ)^2 := by
    have h1 := mul_le_mul (hab.le.trans hb) hb (by linarith) (by norm_num : 0 ≤ (8/5:ℝ))
    nlinarith only [h1]
  have hcross : 6*((3-a)*(3-b)) < (9-a)*(9-b) := by
    nlinarith only [ha,hab,hb,habmax]
  have hdiff : 0 < 3/((3-a)*(3-b))-18/((9-a)*(9-b)) := by
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ (mul_pos h9a h9b) (mul_pos h3a h3b)).mpr
    linarith [mul_lt_mul_of_pos_left hcross (by norm_num : (0:ℝ)<3)]
  have he : phaseLogD s-phaseLogD t =
      (b-a)*(3/((3-a)*(3-b))-18/((9-a)*(9-b))) := by
    change (1-a/(3-a)+2*a/(9-a))-(1-b/(3-b)+2*b/(9-b))=_
    field_simp [h3a.ne',h3b.ne',h9a.ne',h9b.ne'] <;> ring
  apply sub_pos.mp
  rw [he]
  exact mul_pos (sub_pos.mpr hab) hdiff

lemma interPhaseLog_slope_anti {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : Real.exp t ≤ 8/5) :
    phaseLog t/t < phaseLog s/s := by
  have hder (x : ℝ) (hx : x ≤ t) := interPhaseLog_deriv x ((Real.exp_le_exp.mpr hx).trans ht)
  obtain ⟨c,hc,hec⟩ := exists_hasDerivAt_eq_slope phaseLog phaseLogD hs
    (fun x hx=>(hder x (hx.2.trans hst.le)).continuousAt.continuousWithinAt)
    (fun x hx=>hder x (hx.2.le.trans hst.le))
  obtain ⟨d,hd,hed⟩ := exists_hasDerivAt_eq_slope phaseLog phaseLogD hst
    (fun x hx=>(hder x hx.2).continuousAt.continuousWithinAt)
    (fun x hx=>hder x hx.2.le)
  have h := interPhaseLogD_anti hc.1.le (hc.2.trans hd.1) ((Real.exp_le_exp.mpr hd.2.le).trans ht)
  rw [hec,hed,phaseLog_zero,sub_zero,sub_zero] at h
  have hh := (div_lt_div_iff₀ (sub_pos.mpr hst) hs).mp h
  exact (div_lt_div_iff₀ (hs.trans hst) hs).mpr (by nlinarith only [hh])

/-- New extension of previously verified phaseIndex monotonicity
to 5/2 <= p, with unchanged actual phase definition. -/
theorem interPhaseIndex_mono {p q : ℝ} (hp : 5/2 ≤ p) (hpq : p < q) :
    phaseIndex p < phaseIndex q := by
  let s := Real.log 3/q
  let t := Real.log 3/p
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hs : 0 < s := div_pos hlog (by linarith)
  have hst : s < t := by
    dsimp [s,t]
    apply (div_lt_div_iff₀ (by linarith : 0 < q) (by linarith : 0 < p)).mpr
    exact mul_lt_mul_of_pos_left hpq hlog
  have ht : Real.exp t ≤ 8/5 := by dsimp [t]; rw [←phase_alpha_exp]; exact (interAlpha_wide hp).2
  have h := interPhaseLog_slope_anti hs hst ht
  have hpEq : phaseIndex p=Real.log 3*(phaseLog t/t) := by
    unfold phaseIndex t
    field_simp [show p≠0 by linarith,hlog.ne'] <;> ring
  have hqEq : phaseIndex q=Real.log 3*(phaseLog s/s) := by
    unfold phaseIndex s
    field_simp [show q≠0 by linarith,hlog.ne'] <;> ring
  rw [hpEq,hqEq]
  exact mul_lt_mul_of_pos_left h hlog

lemma interPhaseIndex_exp {p : ℝ} (hp : 5/2 ≤ p) :
    Real.exp (phaseIndex p)=(outerRatio (alphaSix p))^p := by
  obtain ⟨ha,ha'⟩ := interAlpha_wide hp
  have hbound : Real.exp (Real.log 3/p) ≤ 8/5 := by rw [←phase_alpha_exp]; exact ha'
  unfold phaseIndex
  rw [interPhaseLog_eq hbound,←phase_alpha_exp,Real.rpow_def_of_pos (interPhaseRatio_pos ha ha')]
  congr 1 <;> ring

def interCross (p : ℝ) := (9-3*alphaSix p)/(9-alphaSix p)

lemma interCross_range {p : ℝ} (hp : 5/2 ≤ p) :
    1/2 ≤ interCross p ∧ interCross p ≤ 1 := by
  obtain ⟨ha,hb⟩ := interAlpha_wide hp
  have hd : 0 < 9-alphaSix p := by linarith
  unfold interCross
  exact ⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith)⟩

lemma interCross_alpha_pow {p : ℝ} (hp : 5/2 ≤ p) :
    (alphaSix p)^p=3 := by
  unfold alphaSix
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3),
    show (1:ℝ)/p*p=1 by field_simp [show p≠0 by linarith],Real.rpow_one]

lemma interCross_exact {p : ℝ} (hp : 5/2 ≤ p) :
    interCut p (interCross p)=Real.exp (phaseIndex p)*(3/4:ℝ)^p := by
  obtain ⟨ha,hb⟩ := interAlpha_wide hp
  have hd : 9-alphaSix p≠0 := by linarith
  have hr := interCross_range hp
  have he : interBase (interCross p)=alphaSix p * interBase (interCross p/3) := by
    unfold interBase interCross g
    field_simp [hd] <;> ring
  have he2 : interBase (interCross p)=outerRatio (alphaSix p)*(3/4) := by
    unfold interBase interCross outerRatio g
    field_simp [hd] <;> ring
  have hF : interF p (interCross p)=3*interF p (interCross p/3) := by
    unfold interF
    rw [he,Real.mul_rpow (by linarith) (interBase_bounds (by linarith [hr.1]) (by linarith [hr.2])).1,
      interCross_alpha_pow hp]
  unfold interCut
  rw [←hF,max_self,interF,he2,Real.mul_rpow (interPhaseRatio_pos ha hb).le (by norm_num),←interPhaseIndex_exp hp]

lemma interCross_minimax {p r : ℝ} (hp : 5/2 ≤ p) (hr : 1/2 ≤ r) (hr1 : r ≤ 1) :
    interCut p (interCross p) ≤ interCut p r := by
  obtain ⟨ha,hb⟩ := interAlpha_wide hp
  have hd : 9-alphaSix p≠0 := by linarith
  have hc := interCross_range hp
  have he : interBase (interCross p)=alphaSix p * interBase (interCross p/3) := by
    unfold interBase interCross g
    field_simp [hd] <;> ring
  have hF : interF p (interCross p)=3*interF p (interCross p/3) := by
    unfold interF
    rw [he,Real.mul_rpow (by linarith) (interBase_bounds (by linarith [hc.1]) (by linarith [hc.2])).1,
      interCross_alpha_pow hp]
  by_cases H : interCross p ≤ r
  · unfold interCut
    rw [hF,max_self]
    exact (mul_le_mul_of_nonneg_left
      (interF_mono (by linarith) (by linarith [hc.1]) (by linarith) (by linarith)) (by norm_num)).trans (le_max_right _ _)
  · unfold interCut
    rw [←hF,max_self]
    have hmono : interF p (interCross p) ≤ interF p r := by
      rw [←interF_symmetry p (interCross p),←interF_symmetry p r]
      exact interF_mono (by linarith) (by linarith [hc.2]) (by linarith) (by linarith)
    exact hmono.trans (le_max_left _ _)

lemma interCross_three_cap :
    interCut 3 (61834/100000:ℝ)<673/800 := by
  unfold interCut interF
  apply max_lt
  · rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num [interBase,g]
  · rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num [interBase,g]

theorem inter_high_gap_tighter {p x : ℝ} (hp : 5/2 ≤ p) (hp3 : p ≤ 3)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r ≤ 1 ∧ interCut p r+1/400 < interPair p x := by
  have h3 := (interCross_minimax (p:=3) (r:=61834/100000)
    (by norm_num) (by norm_num) (by norm_num)).trans_lt interCross_three_cap
  rw [interCross_exact (by norm_num : (5/2:ℝ) ≤ 3),
    show (3/4:ℝ)^(3:ℝ)=27/64 by rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]; norm_num] at h3
  have hE : Real.exp (phaseIndex p) ≤ Real.exp (phaseIndex 3) := by
    rcases eq_or_lt_of_le hp3 with rfl|h
    · exact le_rfl
    · exact (Real.exp_lt_exp.mpr (interPhaseIndex_mono hp h)).le
  have hcap : Real.exp (phaseIndex p)<1346/675 := by linarith only [hE,h3]
  have hscale0 : 0 < (3/4:ℝ)^p := Real.rpow_pos_of_pos (by norm_num) _
  have hscale : (27/64:ℝ) ≤ (3/4:ℝ)^p := by
    have h := Real.rpow_le_rpow_of_exponent_ge' (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) ≤ 1) (by linarith : 0 ≤ p) hp3
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at h
    norm_num at h
    exact h
  have hbase := interPair_high_lower hp hx hx1
  have H := mul_lt_mul_of_pos_right hcap hscale0
  have hr := interCross_range hp
  refine ⟨interCross p,hr.1,hr.2,?_⟩
  rw [interCross_exact hp]
  linarith only [H,hscale,hbase]

#print axioms interPhaseIndex_mono
#print axioms interCross_exact
#print axioms interCross_minimax
#print axioms interCross_three_cap
#print axioms inter_high_gap_tighter
end
end SparsePartition.RealPower
