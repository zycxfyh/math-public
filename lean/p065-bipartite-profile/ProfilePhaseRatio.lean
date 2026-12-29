import ProfilePhaseSupport
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

namespace SparsePartition.RealPower
noncomputable section
open Set
open scoped Topology

def phaseLog (t : ℝ) : ℝ :=
  Real.log 32+t+Real.log (3-Real.exp t)-2*Real.log (9-Real.exp t)
def phaseLogD (t : ℝ) : ℝ :=
  1-Real.exp t/(3-Real.exp t)+2*Real.exp t/(9-Real.exp t)
def phaseIndex (p : ℝ) : ℝ := p*phaseLog (Real.log 3/p)

lemma phase_ratio_pos {a : ℝ} (ha : 1≤a) (ha' : a≤13/9) : 0<outerRatio a := by
  unfold outerRatio
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (sq_pos_of_ne_zero (by linarith))

lemma phaseLog_eq {t : ℝ} (h : Real.exp t≤13/9) :
    phaseLog t=Real.log (outerRatio (Real.exp t)) := by
  have hp := Real.exp_pos t
  have h3 : 0<3-Real.exp t := by linarith
  have h9 : 0<9-Real.exp t := by linarith
  unfold phaseLog outerRatio
  rw [Real.log_div (ne_of_gt (mul_pos (mul_pos (by norm_num) hp) h3))
    (ne_of_gt (sq_pos_of_ne_zero h9.ne')),
    Real.log_mul (ne_of_gt (mul_pos (by norm_num) hp)) h3.ne',
    Real.log_mul (by norm_num) hp.ne',Real.log_exp,Real.log_pow]
  ring

lemma phaseLog_zero : phaseLog 0=0 := by
  rw [phaseLog_eq (by norm_num),Real.exp_zero,show outerRatio 1=1 by norm_num [outerRatio],Real.log_one]

lemma phaseLog_deriv (t : ℝ) (h : Real.exp t≤13/9) :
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

lemma phaseLogD_strict_anti {s t : ℝ} (hs : 0≤s) (hst : s<t) (ht : Real.exp t≤13/9) :
    phaseLogD t<phaseLogD s := by
  let a := Real.exp s
  let b := Real.exp t
  have ha : 1≤a := by dsimp [a]; simpa using Real.exp_le_exp.mpr hs
  have hab : a<b := Real.exp_lt_exp.mpr hst
  have hb : b≤13/9 := ht
  have h3a : 0<3-a := by linarith
  have h3b : 0<3-b := by linarith
  have h9a : 0<9-a := by linarith
  have h9b : 0<9-b := by linarith
  have habmax : a*b≤(13/9:ℝ)^2 := by
    have h1 := mul_le_mul (hab.le.trans hb) hb (by linarith) (by norm_num : 0≤(13/9:ℝ))
    nlinarith only [h1]
  have hcross : 6*((3-a)*(3-b))<(9-a)*(9-b) := by nlinarith only [ha,hab,hb,habmax]
  have hdiff : 0<3/((3-a)*(3-b))-18/((9-a)*(9-b)) := by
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

lemma phaseLog_slope_strict_anti {s t : ℝ} (hs : 0<s) (hst : s<t) (ht : Real.exp t≤13/9) :
    phaseLog t/t<phaseLog s/s := by
  have hder (x : ℝ) (hx : x≤t) := phaseLog_deriv x ((Real.exp_le_exp.mpr hx).trans ht)
  obtain ⟨c,hc,hec⟩ := exists_hasDerivAt_eq_slope phaseLog phaseLogD hs
    (fun x hx=>(hder x (hx.2.trans hst.le)).continuousAt.continuousWithinAt)
    (fun x hx=>hder x (hx.2.le.trans hst.le))
  obtain ⟨d,hd,hed⟩ := exists_hasDerivAt_eq_slope phaseLog phaseLogD hst
    (fun x hx=>(hder x hx.2).continuousAt.continuousWithinAt)
    (fun x hx=>hder x hx.2.le)
  have h := phaseLogD_strict_anti hc.1.le (hc.2.trans hd.1) ((Real.exp_le_exp.mpr hd.2.le).trans ht)
  rw [hec,hed,phaseLog_zero,sub_zero,sub_zero] at h
  have hh := (div_lt_div_iff₀ (sub_pos.mpr hst) hs).mp h
  exact (div_lt_div_iff₀ (hs.trans hst) hs).mpr (by nlinarith only [hh])

lemma phase_alpha_exp {p : ℝ} : alphaSix p=Real.exp (Real.log 3/p) := by
  unfold alphaSix
  rw [Real.rpow_def_of_pos (by norm_num : 0<(3:ℝ))]
  congr 1 <;> ring

theorem phaseIndex_strict_mono {p q : ℝ} (hp : 3≤p) (hpq : p<q) :
    phaseIndex p<phaseIndex q := by
  let s := Real.log 3/q
  let t := Real.log 3/p
  have hlog : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hs : 0<s := div_pos hlog (by linarith)
  have hst : s<t := by
    dsimp [s,t]
    apply (div_lt_div_iff₀ (by linarith : 0<q) (by linarith : 0<p)).mpr
    exact mul_lt_mul_of_pos_left hpq hlog
  have ht : Real.exp t≤13/9 := by dsimp [t]; rw [←phase_alpha_exp]; exact (phase_alpha_bounds hp).2
  have h := phaseLog_slope_strict_anti hs hst ht
  have hpEq : phaseIndex p=Real.log 3*(phaseLog t/t) := by
    unfold phaseIndex t
    field_simp [show p≠0 by linarith,hlog.ne'] <;> ring
  have hqEq : phaseIndex q=Real.log 3*(phaseLog s/s) := by
    unfold phaseIndex s
    field_simp [show q≠0 by linarith,hlog.ne'] <;> ring
  rw [hpEq,hqEq]
  exact mul_lt_mul_of_pos_left h hlog

lemma phase_ratio_mono {a b : ℝ} (ha : 1≤a) (hab : a≤b) (hb : b≤13/9) :
    outerRatio a≤outerRatio b := by
  have hda : 0<9-a := by linarith
  have hdb : 0<9-b := by linarith
  have hP : 0≤243-81*(a+b)+15*a*b := by
    nlinarith only [hab,hb,mul_nonneg (show 0≤a by linarith) (show 0≤b by linarith)]
  have he : b*(3-b)*(9-a)^2-a*(3-a)*(9-b)^2=(b-a)*(243-81*(a+b)+15*a*b) := by ring
  have hh := mul_nonneg (sub_nonneg.mpr hab) hP
  rw [←he] at hh
  unfold outerRatio
  apply (div_le_div_iff₀ (pow_pos hda _) (pow_pos hdb _)).mpr
  nlinarith only [hh]

lemma phaseIndex_exp {p : ℝ} (hp : 3≤p) :
    Real.exp (phaseIndex p)=(outerRatio (alphaSix p))^p := by
  obtain ⟨ha,ha'⟩ := phase_alpha_bounds hp
  have hbound : Real.exp (Real.log 3/p)≤13/9 := by rw [←phase_alpha_exp]; exact ha'
  unfold phaseIndex
  rw [phaseLog_eq hbound,←phase_alpha_exp,Real.rpow_def_of_pos (phase_ratio_pos ha.le ha')]
  congr 1 <;> ring

lemma phaseIndex_three_lt : phaseIndex 3<Real.log 2 := by
  obtain ⟨ha,hb⟩ := phase_alpha_bounds (p:=3) (by norm_num)
  have h := phase_ratio_mono ha.le hb (by norm_num : (13/9:ℝ)≤13/9)
  have hpow := Real.rpow_le_rpow (phase_ratio_pos ha.le hb).le h (by norm_num : (0:ℝ)≤3)
  have h2 : outerRatio (13/9:ℝ)^(3:ℝ)<2 := by
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num [outerRatio]
  apply Real.exp_lt_exp.mp
  rw [phaseIndex_exp (by norm_num),Real.exp_log (by norm_num)]
  exact hpow.trans_lt h2

lemma phaseIndex_four_gt : Real.log 2<phaseIndex 4 := by
  obtain ⟨ha,hb⟩ := phase_alpha_bounds (p:=4) (by norm_num)
  have h0 : 13/10≤alphaSix 4 := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(13/10:ℝ)) (by linarith : 0≤alphaSix 4)
      (by norm_num : (0:ℝ)<4)).mp
    rw [phase_alpha_pow (by norm_num),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have h := phase_ratio_mono (by norm_num : 1≤(13/10:ℝ)) h0 hb
  have hh := Real.rpow_le_rpow (phase_ratio_pos (by norm_num : 1≤(13/10:ℝ)) (by norm_num)).le h
    (by norm_num : (0:ℝ)≤4)
  have h2 : 2<outerRatio (13/10:ℝ)^(4:ℝ) := by
    rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    norm_num [outerRatio]
  apply Real.exp_lt_exp.mp
  rw [phaseIndex_exp (by norm_num),Real.exp_log (by norm_num)]
  exact h2.trans_le hh

lemma phaseIndex_cont {p : ℝ} (hp : 3≤p) : ContinuousAt phaseIndex p := by
  have hT : ContinuousAt (fun q:ℝ=>Real.log 3/q) p :=
    continuousAt_const.div continuousAt_id (by linarith)
  have hB : Real.exp (Real.log 3/p)≤13/9 := by
    rw [←phase_alpha_exp]
    exact (phase_alpha_bounds hp).2
  have hL := (phaseLog_deriv (Real.log 3/p) hB).continuousAt
  unfold phaseIndex
  exact continuousAt_id.mul (hL.comp hT)

lemma phase_sigma_power_ratio {p : ℝ} (hp : 3≤p) :
    F 1 p (sigmaSix p)=Real.exp (phaseIndex p)*F 1 p quarter := by
  obtain ⟨ha,hb⟩ := phase_alpha_bounds hp
  have hd : 9-alphaSix p≠0 := by linarith
  have he : g 1 (sigmaSix p)=outerRatio (alphaSix p)*g 1 quarter := by
    rw [g_quarter]
    unfold sigmaSix outerRatio g
    field_simp [hd] <;> ring
  rw [phaseIndex_exp hp]
  unfold F
  rw [he,Real.mul_rpow (phase_ratio_pos ha.le hb).le (by rw [g_quarter]; norm_num)]

/-- Unique exact crossover p₀ ∈ (3,4); no numerical root-finding is assumed. -/
theorem phase_exponent_unique :
    ∃ p₀ : ℝ, 3<p₀ ∧ p₀<4 ∧ ∀ p,3≤p →
       (F 1 p (sigmaSix p)<2*F 1 p quarter ↔ p<p₀) ∧
       (F 1 p (sigmaSix p)=2*F 1 p quarter ↔ p=p₀) ∧
       (2*F 1 p quarter<F 1 p (sigmaSix p) ↔ p₀<p) := by
  have hc : ContinuousOn phaseIndex (Icc (3:ℝ) 4) := fun p hp=>
    (phaseIndex_cont hp.1).continuousWithinAt
  obtain ⟨p₀,hp₀,hroot⟩ := (intermediate_value_Ioo (by norm_num : (3:ℝ)≤4) hc)
    ⟨phaseIndex_three_lt,phaseIndex_four_gt⟩
  refine ⟨p₀,hp₀.1,hp₀.2,?_⟩
  intro p hp
  have hpos : 0<F 1 p quarter := by unfold F; rw [g_quarter]; exact Real.rpow_pos_of_pos (by norm_num) _
  have h0 : Real.exp (phaseIndex p₀)=2 := by rw [hroot,Real.exp_log (by norm_num)]
  have hlt : phaseIndex p<phaseIndex p₀ ↔ p<p₀ := by
    constructor
    · intro hh
      by_contra! h
      rcases eq_or_lt_of_le h with rfl|h
      · exact (lt_irrefl _ hh)
      · exact (not_lt_of_ge (phaseIndex_strict_mono hp₀.1.le h).le) hh
    · exact phaseIndex_strict_mono hp
  have hgt : phaseIndex p₀<phaseIndex p ↔ p₀<p := by
    constructor
    · intro hh
      by_contra! h
      rcases eq_or_lt_of_le h with rfl|h
      · exact (lt_irrefl _ hh)
      · exact (not_lt_of_ge (phaseIndex_strict_mono hp h).le) hh
    · exact phaseIndex_strict_mono hp₀.1.le
  have heq : phaseIndex p=phaseIndex p₀ ↔ p=p₀ := by
    constructor
    · intro h
      rcases lt_trichotomy p p₀ with h'|h'|h'
      · exact False.elim ((phaseIndex_strict_mono hp h').ne h)
      · exact h'
      · exact False.elim ((phaseIndex_strict_mono hp₀.1.le h').ne h.symm)
    · intro h; rw [h]
  have hmul (a b : ℝ) : Real.exp a*F 1 p quarter<Real.exp b*F 1 p quarter ↔ a<b := by
    constructor
    · intro hh
      apply Real.exp_lt_exp.mp
      by_contra! hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hn hpos.le)) hh
    · intro hh
      exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hh) hpos
  have hmulEq (a b : ℝ) : Real.exp a*F 1 p quarter=Real.exp b*F 1 p quarter ↔ a=b := by
    constructor
    · intro hh
      exact Real.exp_injective (mul_right_cancel₀ hpos.ne' hh)
    · intro hh; rw [hh]
  rw [phase_sigma_power_ratio hp,←h0,hmul,hmulEq,hmul]
  exact ⟨hlt,heq,hgt⟩

#print axioms phaseIndex_strict_mono
#print axioms phase_exponent_unique
end
end SparsePartition.RealPower
