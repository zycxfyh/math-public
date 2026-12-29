import ProfileInnerPowerLog

namespace SparsePartition.RealPower
noncomputable section
open Set

def innerPair (m b p x : ℝ) : ℝ := F m p x+F m p (b-x)
def innerPairD (m b p x : ℝ) : ℝ := D m p x-D m p (b-x)
def innerPairA (m b : ℝ) : ℝ := (m-b)/b
def innerPairU (b x : ℝ) : ℝ := (b-2*x)/b
def innerPairCutoff (m b : ℝ) : ℝ := innerCurveCutoff (innerPairA m b)

lemma innerPairA_ge {m b : ℝ} (hb : 0< b) (hm : 2*b≤ m) :
    1≤ innerPairA m b := by
  unfold innerPairA
  apply (le_div_iff₀ hb).mpr
  linarith

lemma innerPairU_range {b x : ℝ} (hx : 0< x) (hxb : 2*x< b) :
    0< innerPairU b x ∧ innerPairU b x<1 := by
  have hb : 0< b := by linarith
  unfold innerPairU
  exact ⟨div_pos (by linarith) hb,(div_lt_iff₀ hb).mpr (by linarith)⟩

lemma innerCurveCutoff_range {A : ℝ} (hA : 1≤ A) :
    1< innerCurveCutoff A ∧ innerCurveCutoff A≤5/2 := by
  have hA0 : 0< A := by linarith
  have hz : 0<2*A^2 := mul_pos (by norm_num) (pow_pos hA0 2)
  have H : 0≤(A-1)*(3*A+1) := mul_nonneg (by linarith) (by linarith)
  unfold innerCurveCutoff
  constructor
  · have := div_pos (show 0<2*A+1 by linarith) hz
    linarith
  · have H' : (2*A+1)/(2*A^2)≤(3/2:ℝ) := by
      apply (div_le_iff₀ hz).mpr
      nlinarith only [H]
    linarith

lemma innerPair_deriv {m b p : ℝ} (hp : 1≤ p) (x : ℝ) :
    HasDerivAt (innerPair m b p) (innerPairD m b p x) x := by
  have h1 := first_deriv (m:=m) hp x
  have h2 := (first_deriv (m:=m) hp (b-x)).comp x
    ((hasDerivAt_const x b).sub (hasDerivAt_id x))
  convert h1.add h2 using 1
  · funext y
    rfl
  · simp [innerPairD] <;> ring

lemma innerPair_sign {m b p x : ℝ} (hm : 2*b≤ m)
    (hp : 1≤ p) (hx : 0< x) (hxb : 2*x< b) :
    (0≤ innerPairD m b p x ↔ 0≤ innerLogH (innerPairA m b) p (innerPairU b x)) ∧
    (0< innerPairD m b p x ↔ 0< innerLogH (innerPairA m b) p (innerPairU b x)) := by
  have hb : 0< b := by linarith
  let A := innerPairA m b
  let u := innerPairU b x
  let C := 2*A+1
  have hA : 1≤ A := innerPairA_ge hb hm
  have hu : 0< u := (innerPairU_range hx hxb).1
  have hu1 : u<1 := (innerPairU_range hx hxb).2
  have hC : 3≤ C := by dsimp [C]; linarith
  have hmA : m=b*(A+1) := by
    dsimp [A,innerPairA]
    field_simp [hb.ne'] <;> ring
  have hxu : x=b*(1-u)/2 := by
    dsimp [u,innerPairU]
    field_simp [hb.ne'] <;> ring
  have hyu : b-x=b*(1+u)/2 := by
    dsimp [u,innerPairU]
    field_simp [hb.ne'] <;> ring
  let L := (A+u)/(A-u)
  let R := ((1+u)*(C-u))/((1-u)*(C+u))
  have hAu : 0< A-u := by linarith
  have hAp : 0< A+u := by linarith
  have h1u : 0<1-u := by linarith
  have h1p : 0<1+u := by linarith
  have hCu : 0< C-u := by linarith
  have hCp : 0< C+u := by linarith
  have hL : 0< L := div_pos hAp hAu
  have hR : 0< R := div_pos (mul_pos h1p hCu) (mul_pos h1u hCp)
  have hfacnum : m-2*x=b*(A+u) := by rw [hmA,hxu]; ring
  have hfacden : m-2*(b-x)=b*(A-u) := by rw [hmA,hyu]; ring
  have hLform : m-2*x=L*(m-2*(b-x)) := by
    rw [hfacnum,hfacden]
    dsimp [L]
    field_simp [hAu.ne'] <;> ring
  have hgx : g m x=b^2/4*((1-u)*(C+u)) := by
    unfold g
    rw [hmA,hxu]
    dsimp only [C]
    ring
  have hgy : g m (b-x)=b^2/4*((1+u)*(C-u)) := by
    unfold g
    rw [hmA,hyu]
    dsimp only [C]
    ring
  have hxg : 0< g m x := g_positive hx (by linarith)
  have hRform : g m (b-x)=R*g m x := by
    rw [hgx,hgy]
    dsimp only [R]
    field_simp [h1u.ne',hCp.ne'] <;> ring
  have hYpow : g m (b-x)^(p-1)=R^(p-1)*g m x^(p-1) := by
    rw [hRform,Real.mul_rpow hR.le hxg.le]
  have hfac : innerPairD m b p x=
      (p*(m-2*(b-x))*g m x^(p-1))*(L-R^(p-1)) := by
    unfold innerPairD D
    rw [hYpow,hLform]
    ring
  have hf0 : 0< p*(m-2*(b-x))*g m x^(p-1) := by
    apply mul_pos (mul_pos (by linarith) (by linarith))
    exact Real.rpow_pos_of_pos hxg _
  have hlogL : Real.log L=innerLogL A u := by
    unfold innerLogL
    dsimp only [L]
    rw [Real.log_div hAp.ne' hAu.ne']
  have hlogR : Real.log R=innerLogR A u := by
    unfold innerLogR
    dsimp only [R,C]
    rw [Real.log_div (mul_pos h1p hCu).ne' (mul_pos h1u hCp).ne',
      Real.log_mul h1p.ne' hCu.ne',Real.log_mul h1u.ne' hCp.ne']
    ring
  have hn : R^(p-1)≤ L ↔ 0≤ innerLogH A p u := by
    rw [Real.rpow_le_iff_le_log hR hL,hlogL,hlogR,innerLogH]
    exact sub_nonneg.symm
  have hs : R^(p-1)< L ↔ 0< innerLogH A p u := by
    rw [Real.rpow_lt_iff_lt_log hR hL,hlogL,hlogR,innerLogH]
    exact sub_pos.symm
  change (0≤ innerPairD m b p x ↔ 0≤ innerLogH A p u) ∧
    (0< innerPairD m b p x ↔ 0< innerLogH A p u)
  rw [hfac,←hn,←hs]
  constructor
  · constructor
    · intro H
      by_contra! he
      exact (not_lt_of_ge H) (mul_neg_of_pos_of_neg hf0 (sub_neg.mpr he))
    · intro H
      exact mul_nonneg hf0.le (sub_nonneg.mpr H)
  · constructor
    · intro H
      by_contra! he
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hf0.le (sub_nonpos.mpr he))) H
    · intro H
      exact mul_pos hf0 (sub_pos.mpr H)

theorem innerPairD_positive_propagates {m b p x y : ℝ} (hm : 2*b≤ m)
    (hp : 1≤ p) (hx : 0< x) (hxy : x< y) (hy : 2*y< b)
    (hD : 0≤ innerPairD m b p x) : 0< innerPairD m b p y := by
  have hy0 := hx.trans hxy
  have hb : 0< b := by linarith
  have hu : innerPairU b y< innerPairU b x := by
    unfold innerPairU
    exact div_lt_div_of_pos_right (by linarith) hb
  have H := (innerPair_sign hm hp hx (by linarith)).1.mp hD
  apply (innerPair_sign hm hp hy0 hy).2.mpr
  by_contra! hn
  exact (not_lt_of_ge H) (innerLog_negative_propagates (innerPairA_ge hb hm)
    (innerPairU_range hy0 hy).1 hu (innerPairU_range hx (by linarith)).2 hn)

lemma innerPairD_high_negative {m b p x : ℝ} (hm : 2*b≤ m)
    (hp : innerPairCutoff m b≤ p) (hx : 0< x) (hxb : 2*x< b) :
    innerPairD m b p x<0 := by
  have hb : 0< b := by linarith
  have hA := innerPairA_ge hb hm
  have hp1 : 1≤ p := (innerCurveCutoff_range hA).1.le.trans hp
  have hu := innerPairU_range hx hxb
  have H := innerLog_high_negative hA hp hu.1 hu.2
  by_contra! he
  exact (not_lt_of_ge ((innerPair_sign hm hp1 hx hxb).1.mp he)) H

lemma innerPair_slope {m b p x y : ℝ} (hp : 1≤ p) (hxy : x< y) :
    ∃ c∈Ioo x y, innerPairD m b p c=(innerPair m b p y-innerPair m b p x)/(y-x) := by
  have hc : ContinuousOn (innerPair m b p) (Icc x y) :=
    fun z _ => (innerPair_deriv hp z).continuousAt.continuousWithinAt
  exact exists_hasDerivAt_eq_slope (innerPair m b p) (innerPairD m b p)
    hxy hc (fun z _=>innerPair_deriv hp z)

def innerStep (m b : ℕ) (p : ℝ) (z : ℕ) :=
  innerPair m b p ((z:ℝ)+1)-innerPair m b p z

lemma innerStep_slope (m b : ℕ) {p : ℝ} (hp : 1≤ p) (z : ℕ) :
    ∃ c∈Ioo (z:ℝ) ((z:ℝ)+1), innerPairD m b p c=innerStep m b p z := by
  obtain ⟨c,hc,he⟩ := innerPair_slope (m:=(m:ℝ)) (b:=(b:ℝ)) hp
    (show (z:ℝ)<(z:ℝ)+1 by linarith)
  exact ⟨c,hc,by simpa [innerStep] using he⟩

theorem innerStep_positive_propagates {m b i j : ℕ} {p : ℝ}
    (hm : 2*b≤ m) (hp : 1≤ p) (hij : i< j) (hj : j< b/2)
    (hstep : 0≤ innerStep m b p i) : 0< innerStep m b p j := by
  obtain ⟨x,hx,hxe⟩ := innerStep_slope m b hp i
  obtain ⟨y,hy,hye⟩ := innerStep_slope m b hp j
  have hmR : 2*(b:ℝ)≤ m := by exact_mod_cast hm
  have h0 : 0< x := by linarith [hx.1,show (0:ℝ)≤ i by positivity]
  have hcast : (i:ℝ)+1≤ j := by exact_mod_cast (show i+1≤ j by omega)
  have hxy : x< y := by linarith [hx.2,hy.1]
  have hcast' : 2*((j:ℝ)+1)≤ b := by exact_mod_cast (show 2*(j+1)≤ b by omega)
  rw [←hye]
  exact innerPairD_positive_propagates hmR hp h0 hxy (by linarith [hy.2])
    (by simpa [hxe] using hstep)

theorem innerStep_high_negative {m b z : ℕ} {p : ℝ}
    (hm : 2*b≤ m) (hp : innerPairCutoff m b≤ p) (hz : z< b/2) :
    innerStep m b p z<0 := by
  have hb : 0<(b:ℝ) := by exact_mod_cast (show 0< b by omega)
  have hmR : 2*(b:ℝ)≤ m := by exact_mod_cast hm
  have hp1 : 1≤ p := (innerCurveCutoff_range (innerPairA_ge hb hmR)).1.le.trans hp
  obtain ⟨x,hx,he⟩ := innerStep_slope m b hp1 z
  have hcast : 2*((z:ℝ)+1)≤ b := by exact_mod_cast (show 2*(z+1)≤ b by omega)
  rw [←he]
  exact innerPairD_high_negative hmR hp
    (by linarith [hx.1,show (0:ℝ)≤ z by positivity]) (by linarith [hx.2])

lemma innerPair_one (m b x : ℝ) :
    innerPair m b 1 x=b*(m-b)+2*x*(b-x) := by
  simp [innerPair,F,g,Real.rpow_one] <;> ring

lemma innerPair_two (m b x : ℝ) :
    innerPair m b 2 x=(b*(m-b))^2+2*(x*(b-x))*(x*(b-x)-(m-b)*(m-2*b)) := by
  simp [innerPair,F,g,Real.rpow_two] <;> ring

lemma innerStep_one_positive {m b z : ℕ} (hz : z< b/2) :
    0< innerStep m b 1 z := by
  have hh : 2*((z:ℝ)+1)≤ b := by exact_mod_cast (show 2*(z+1)≤ b by omega)
  unfold innerStep
  rw [innerPair_one,innerPair_one]
  nlinarith

lemma innerStep_two_sign {m b z : ℕ} (hz : z< b/2) :
    let s := (z:ℝ)*((b:ℝ)-z)
    let t := ((z:ℝ)+1)*((b:ℝ)-z-1)
    (innerStep m b 2 z≤0 ↔ s+t≤((m:ℝ)-b)*((m:ℝ)-2*b)) ∧
    (0≤ innerStep m b 2 z ↔ ((m:ℝ)-b)*((m:ℝ)-2*b)≤ s+t) := by
  dsimp only
  have hh : 2*((z:ℝ)+1)≤ b := by exact_mod_cast (show 2*(z+1)≤ b by omega)
  let s := (z:ℝ)*((b:ℝ)-z)
  let t := ((z:ℝ)+1)*((b:ℝ)-z-1)
  let B := ((m:ℝ)-b)*((m:ℝ)-2*b)
  have ht : s< t := by dsimp [s,t]; nlinarith
  have H : innerStep m b 2 z=2*(t-s)*(s+t-B) := by
    unfold innerStep
    rw [innerPair_two,innerPair_two]
    dsimp [s,t,B]
    ring
  change (innerStep m b 2 z≤0 ↔ s+t≤ B) ∧ (0≤ innerStep m b 2 z ↔ B≤ s+t)
  rw [H]
  have hh0 : 0<2*(t-s) := mul_pos (by norm_num) (sub_pos.mpr ht)
  constructor
  · constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge h) (mul_pos hh0 (sub_pos.mpr hn))
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hh0.le (sub_nonpos.mpr h)
  · constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hh0 (sub_neg.mpr hn))
    · intro h
      exact mul_nonneg hh0.le (sub_nonneg.mpr h)

#print axioms innerPair_sign
#print axioms innerStep_positive_propagates
#print axioms innerStep_high_negative
#print axioms innerStep_two_sign
end
end SparsePartition.RealPower
