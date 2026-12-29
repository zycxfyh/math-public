import ProfileMiddlePowerPair

namespace SparsePartition.RealPower
noncomputable section
open Set

def interBase (x : ℝ) : ℝ := 4*g 1 x
def interF (p x : ℝ) : ℝ := (interBase x)^p
def interPair (p x : ℝ) : ℝ := interF p x+interF p (1/2-x)
def interCut (p r : ℝ) : ℝ := max (interF p r) (3*interF p (r/3))

lemma interBase_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ interBase x ∧ interBase x ≤ 1 := by
  unfold interBase g
  constructor
  · exact mul_nonneg (by norm_num) (mul_nonneg hx (by linarith))
  · nlinarith only [sq_nonneg (2*x-1)]

lemma interF_mono {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1/2) : interF p x ≤ interF p y := by
  unfold interF
  exact Real.rpow_le_rpow (interBase_bounds hx (by linarith)).1
    (mul_le_mul_of_nonneg_left (g_mono hxy (by linarith)) (by norm_num)) hp

lemma interF_symmetry (p x : ℝ) : interF p (1-x)=interF p x := by
  unfold interF interBase g
  congr 1
  ring

lemma interF_antitone_exponent {p q x : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : interF q x ≤ interF p x :=
  Real.rpow_le_rpow_of_exponent_ge' (interBase_bounds hx hx1).1
    (interBase_bounds hx hx1).2 hp hpq

lemma interPair_antitone_exponent {p q x : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hx : 0 ≤ x) (hx1 : x ≤ 1/4) : interPair q x ≤ interPair p x := by
  unfold interPair
  exact add_le_add (interF_antitone_exponent hp hpq hx (by linarith))
    (interF_antitone_exponent hp hpq (by linarith) (by linarith))

lemma interCut_antitone {p q r : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) : interCut q r ≤ interCut p r := by
  unfold interCut
  exact max_le_max (interF_antitone_exponent hp hpq hr hr1)
    (mul_le_mul_of_nonneg_left (interF_antitone_exponent hp hpq (by linarith)
      (by linarith)) (by norm_num))

lemma interPair_scale {p x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    interPair p x=(4:ℝ)^p * middlePair (1/2) p x := by
  unfold interPair interF interBase middlePair F
  have hxg : 0 ≤ g 1 x := mul_nonneg hx (by linarith)
  have hyg : 0 ≤ g 1 (1/2-x) := mul_nonneg (by linarith) (by linarith)
  rw [show 2*(1/2:ℝ)=1 by norm_num,Real.mul_rpow (by norm_num : (0:ℝ)≤4) hxg,
    Real.mul_rpow (by norm_num : (0:ℝ)≤4) hyg]
  ring

lemma interPair_after_increasing {p x0 x : ℝ} (hp : 2<p)
    (hx0 : 0<x0) (hxx : x0 ≤ x) (hx : x ≤ 1/4)
    (hd : 0 ≤ middlePairD (1/2) p x0) :
    interPair p x0 ≤ interPair p x := by
  rcases eq_or_lt_of_le hxx with rfl|hlt
  · exact le_rfl
  obtain ⟨u,hu,he⟩ := middlePair_slope (h:=1/2) (by linarith : 1 ≤ p) hlt
  have H := middlePairD_positive_propagates hp hx0 hu.1 (by linarith [hu.2]) hd
  rw [he] at H
  have H' := (lt_div_iff₀ (sub_pos.mpr hlt)).mp H
  have hm : middlePair (1/2) p x0 ≤ middlePair (1/2) p x := by linarith
  rw [interPair_scale hx0.le (hxx.trans hx),interPair_scale (hx0.le.trans hxx) hx]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

lemma interPair_high_lower {p x : ℝ} (hp : 5/2 ≤ p) (hx : 0 ≤ x) (hx1 : x ≤ 1/4) :
    2*(3/4:ℝ)^p ≤ interPair p x := by
  have hq : interPair p (1/4)=2*(3/4:ℝ)^p := by
    norm_num [interPair,interF,interBase,g] <;> ring
  rw [←hq]
  rcases eq_or_lt_of_le hx1 with h|h
  · rw [h]
  obtain ⟨u,hu,he⟩ := middlePair_slope (h:=1/2) (p:=p) (by linarith) h
  have hm := middlePairD_high_negative (h:=1/2) (x:=u) hp (by linarith [hu.1]) (by linarith [hu.2])
  rw [he] at hm
  have H := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  have hPair : middlePair (1/2) p (1/4) ≤ middlePair (1/2) p x := by linarith
  rw [interPair_scale (by norm_num : (0:ℝ)≤1/4) le_rfl,interPair_scale hx hx1]
  exact mul_le_mul_of_nonneg_left hPair (by positivity)

/-- Compare exact rational real powers by comparing integer powers. -/
lemma interPowUpper {a b : ℝ} {n d : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0<d) (h : a^n ≤ b^d) : a^((n:ℝ)/(d:ℝ)) ≤ b := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have H := Real.rpow_le_rpow (pow_nonneg ha _) h (show 0<(1:ℝ)/d by positivity).le
  rw [←Real.rpow_natCast_mul ha n (1/(d:ℝ)),←Real.rpow_natCast_mul hb d (1/(d:ℝ)),
    show (d:ℝ)*(1/d)=1 by field_simp [hdR.ne'],Real.rpow_one,
    show (n:ℝ)*(1/d)=n/d by ring] at H
  exact H

lemma interPowLower {a b : ℝ} {n d : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0<d) (h : b^d ≤ a^n) : b ≤ a^((n:ℝ)/(d:ℝ)) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have H := Real.rpow_le_rpow (pow_nonneg hb _) h (show 0<(1:ℝ)/d by positivity).le
  rw [←Real.rpow_natCast_mul ha n (1/(d:ℝ)),←Real.rpow_natCast_mul hb d (1/(d:ℝ)),
    show (d:ℝ)*(1/d)=1 by field_simp [hdR.ne'],Real.rpow_one,
    show (n:ℝ)*(1/d)=n/d by ring] at H
  exact H

lemma interPowStrictUpper {a b : ℝ} {n d : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0<d) (h : a^n < b^d) : a^((n:ℝ)/(d:ℝ)) < b := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have H := Real.rpow_lt_rpow (pow_nonneg ha _) h (show 0<(1:ℝ)/d by positivity)
  rw [←Real.rpow_natCast_mul ha n (1/(d:ℝ)),←Real.rpow_natCast_mul hb d (1/(d:ℝ)),
    show (d:ℝ)*(1/d)=1 by field_simp [hdR.ne'],Real.rpow_one,
    show (n:ℝ)*(1/d)=n/d by ring] at H
  exact H

lemma interSlab_lower {l u x A B p : ℝ} (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hlx : l ≤ x) (hxu : x ≤ u) (hu : u ≤ 1/4)
    (hA : A ≤ interF p l) (hB : B ≤ interF p (1/2-u)) :
    A+B ≤ interPair p x := by
  unfold interPair
  exact add_le_add (hA.trans (interF_mono hp hl hlx (by linarith)))
    (hB.trans (interF_mono hp (by linarith) (by linarith) (by linarith)))

/-- Two exact relative cutoff bounds transport to an entire exponent slab. -/
lemma interCut_relative {p lo hi r : ℝ} (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hA : 0 < interBase (r/3)/(3/4))
    (hA1 : interBase (r/3)/(3/4) ≤ 1)
    (hB1 : 1 ≤ interBase r/(3/4))
    (hAlo : (interBase (r/3)/(3/4))^lo ≤ 499/750)
    (hBhi : (interBase r/(3/4))^hi ≤ 499/250) :
    interCut p r ≤ (499/500)*(2*(3/4:ℝ)^p) := by
  let A := interBase (r/3)/(3/4)
  let B := interBase r/(3/4)
  have ha : A^p ≤ 499/750 :=
    (Real.rpow_le_rpow_of_exponent_ge hA hA1 hlo).trans hAlo
  have hb : B^p ≤ 499/250 :=
    (Real.rpow_le_rpow_of_exponent_le hB1 hhi).trans hBhi
  have EA : interBase (r/3)=A*(3/4) := by dsimp [A]; ring
  have EB : interBase r=B*(3/4) := by dsimp [B]; ring
  have HA := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/4) p)
  have HB := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3/4) p)
  unfold interCut
  apply max_le
  · unfold interF
    rw [EB,Real.mul_rpow (show 0 ≤ B from zero_le_one.trans hB1) (by norm_num : (0:ℝ)≤3/4)]
    linarith only [HB]
  · unfold interF
    rw [EA,Real.mul_rpow (show 0 ≤ A from hA.le) (by norm_num : (0:ℝ)≤3/4)]
    linarith only [HA]

#print axioms interPair_high_lower
#print axioms interPowUpper
#print axioms interPowLower
#print axioms interCut_relative
end
end SparsePartition.RealPower
