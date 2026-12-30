/- P045 pairwise square-root bounds with actual integer side counts.
   Wang's geometric area inequalities are explicit assumptions,
   not newly formalized geometric theorems. -/
import P045MixedScalar
namespace P045

theorem sqrt_le_of_sq_le {x y : ℝ} (_hx : 0≤x) (hy : 0≤y) (h : x^2≤y^2) : x≤y := by
  by_contra! hh
  have hp := mul_pos (show 0<x-y by linarith) (show 0<x+y by linarith)
  nlinarith only [hp,h]

/-- Replace the larger area by a tight value and normalize by the smaller.
   The optional 9/8 cap is consumed only when supplied. -/
theorem tight_mix_lower (q w a x y t : ℝ) (hq : 0≤q) (hw : 0<w)
    (hwy : w≤y) (hya : y≤a) (_hax : a≤x) (hx : x≤4/3*w)
    (ht : 0<t) (ht' : t≤1) (hm : a≤t*x+(1-t)*y)
    (hlocal : ∀ s : ℝ,1≤s → s^2≤4/3 →
      (a≤9/8*w → 1/2≤t → s^2≤5/4) →
      q^2*(t*s^2+1-t)≤(t*s+1-t)^2) :
    q*Real.sqrt a≤t*Real.sqrt x+(1-t)*Real.sqrt y := by
  have hy : 0<y := lt_of_lt_of_le hw hwy
  have ha : 0<a := lt_of_lt_of_le hy hya
  let x0 := (a-(1-t)*y)/t
  have h0 : t*x0+(1-t)*y=a := by
    have h := (div_mul_cancel₀ (a-(1-t)*y) ht.ne')
    dsimp [x0]
    nlinarith only [h]
  have hx0y : y≤x0 := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    nlinarith only [h0,hya]
  have hx0x : x0≤x := by
    apply (mul_le_mul_iff_of_pos_left ht).mp
    nlinarith only [h0,hm]
  have hx0 : 0≤x0 := le_trans hy.le hx0y
  let s := Real.sqrt (x0/y)
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=x0/y := Real.sq_sqrt (div_nonneg hx0 hy.le)
  have hs2y : s^2*y=x0 := by rw [hs2,div_mul_cancel₀ _ hy.ne']
  have hs : 1≤s := by
    apply sqrt_le_of_sq_le (by norm_num) hs0
    apply (mul_le_mul_iff_of_pos_right hy).mp
    simpa [hs2y] using hx0y
  have hss : s^2≤4/3 := by
    apply (mul_le_mul_iff_of_pos_right hy).mp
    rw [hs2y]
    linarith
  have hcap (ha' : a≤9/8*w) (ht2 : 1/2≤t) : s^2≤5/4 := by
    have hh : t*(s^2-1)≤1/8 := by
      apply (mul_le_mul_iff_of_pos_right hy).mp
      have hE : (t*(s^2-1))*y=a-y := by
        calc
          (t*(s^2-1))*y=t*(s^2*y)-t*y := by ring
          _ = a-y := by rw [hs2y]; linarith only [h0]
      rw [hE]
      linarith
    have hss' : 0≤s^2-1 := by nlinarith [sq_nonneg (s-1)]
    have hh' := mul_le_mul_of_nonneg_right ht2 hss'
    nlinarith only [hh,hh']
  have hmix := hlocal s hs hss hcap
  have hsqrt : s*Real.sqrt y=Real.sqrt x0 := by
    change Real.sqrt (x0/y)*Real.sqrt y=Real.sqrt x0
    rw [←Real.sqrt_mul (div_nonneg hx0 hy.le),div_mul_cancel₀ _ hy.ne']
  have hE : (t*s^2+1-t)*y=a := by
    calc
      (t*s^2+1-t)*y=t*(s^2*y)+(1-t)*y := by ring
      _ = a := by rw [hs2y,h0]
  have hR : (t*s+1-t)*Real.sqrt y=t*Real.sqrt x0+(1-t)*Real.sqrt y := by
    calc
      (t*s+1-t)*Real.sqrt y=t*(s*Real.sqrt y)+(1-t)*Real.sqrt y := by ring
      _ = _ := by rw [hsqrt]
  have hsq : (q*Real.sqrt a)^2≤(t*Real.sqrt x0+(1-t)*Real.sqrt y)^2 := by
    calc
      (q*Real.sqrt a)^2=q^2*((t*s^2+1-t)*y) := by rw [mul_pow,Real.sq_sqrt ha.le,hE]
      _ = (q^2*(t*s^2+1-t))*y := by ring
      _ ≤ (t*s+1-t)^2*y := mul_le_mul_of_nonneg_right hmix hy.le
      _ = ((t*s+1-t) * Real.sqrt y)^2 := by rw [mul_pow,Real.sq_sqrt hy.le]
      _ = _ := by rw [hR]
  have hRpos : 0≤t*Real.sqrt x0+(1-t)*Real.sqrt y := by
    exact add_nonneg (mul_nonneg ht.le (Real.sqrt_nonneg _))
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hqpos := mul_nonneg hq (Real.sqrt_nonneg a)
  exact (sqrt_le_of_sq_le hqpos hRpos hsq).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx0x) ht.le) _)

/-- Original circumscribed-polygon data: a=A6, b=A4, w=area W.
    All fields are the geometric inputs of Wang §8, with ordinary discrete
    supporting slope. The optional Tammela cap is not built in. -/
structure Areas (w : ℝ) (A : ℕ→ℝ) : Prop where
  wpos : 0<w
  lower : ∀ k,3≤k → w≤A k
  low : ∀ k,3≤k → k≤6 → A 6≤A k
  high : ∀ k,6≤k → A k≤A 6
  upper : ∀ k,4≤k → A k≤A 4
  four_cap : A 4≤4/3*w
  triangle_cap : 3/2*A 6≤A 3
  support : ∀ (k : ℕ),3≤k → A 6+(A 6-A 7)*(6-(k:ℝ))≤A k

theorem triangle_pair_bound (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (j : ℕ) (hj : 6<j) :
    ((j:ℝ)-6)*Real.sqrt (A 3)+3*Real.sqrt (A j)≥
       (((j:ℝ)-6)+3)*Real.sqrt (A 6) := by
  let a := A 6
  let y := A j
  let g := a-A 7
  let e := (j:ℝ)-6
  have he : 1≤e := by
    have hj' : (7:ℝ)≤j := by exact_mod_cast (show 7≤j by omega)
    dsimp [e]
    linarith
  have he' : 0≤e := by linarith
  have hw := h.wpos
  have hya : y≤a := h.high j (by omega)
  have hwy : w≤y := h.lower j (by omega)
  have hwa : w≤a := h.lower 6 (by omega)
  have hg : 0≤g := by dsimp [g,a]; linarith [h.high 7 (by omega)]
  have hfour : a+2*g≤A 4 := by
    have hh := h.support 4 (by omega)
    norm_num at hh
    dsimp [a,g]
    linarith only [hh]
  have hs : a-y≤e*g := by
    dsimp [e,g,a,y]
    nlinarith only [h.support j (by omega)]
  have hgap : a-y≤e*w/9 := by
    have hchoice : a-w≤w/9 ∨ g≤w/9 := by
      by_contra! hn
      linarith only [hfour,h.four_cap,hn.1,hn.2]
    rcases hchoice with h1|h2
    · have hh := mul_le_mul_of_nonneg_right he (show 0≤w/9 by linarith)
      nlinarith only [hh,h1,hwy]
    · have hh := mul_le_mul_of_nonneg_left h2 he'
      nlinarith only [hh,hs]
  have hwroot := Real.sq_sqrt hw.le
  have haroot := Real.sq_sqrt (show 0≤a by linarith)
  have hyroot := Real.sq_sqrt (show 0≤y by linarith)
  have haW := Real.sqrt_le_sqrt hwa
  have hyW := Real.sqrt_le_sqrt hwy
  have hay := Real.sqrt_le_sqrt hya
  have hz : 0<Real.sqrt w := Real.sqrt_pos.2 hw
  have hh := mul_le_mul_of_nonneg_right (show 2*Real.sqrt w≤Real.sqrt a+Real.sqrt y by linarith)
    (show 0≤Real.sqrt a-Real.sqrt y by linarith)
  have hdrop : Real.sqrt a-Real.sqrt y≤e*Real.sqrt w/18 := by
    apply (mul_le_mul_iff_of_pos_left (show 0<2*Real.sqrt w by positivity)).mp
    calc
      2*Real.sqrt w*(Real.sqrt a-Real.sqrt y)
        ≤ (Real.sqrt a+Real.sqrt y)*(Real.sqrt a-Real.sqrt y) := hh
      _ = a-y := by nlinarith only [haroot,hyroot]
      _ ≤ e*w/9 := hgap
      _ = 2*Real.sqrt w*(e*Real.sqrt w/18) := by
        rw [show 2*Real.sqrt w*(e*Real.sqrt w/18)=e*(Real.sqrt w)^2/9 by ring,hwroot]
  have htriangle : 0≤A 3 := hw.le.trans (h.lower 3 (by omega))
  have hlarge : (7/6)*Real.sqrt a≤Real.sqrt (A 3) := by
    apply sqrt_le_of_sq_le (by positivity) (Real.sqrt_nonneg _)
    rw [mul_pow,haroot,Real.sq_sqrt htriangle]
    nlinarith only [h.triangle_cap,show 0≤a by linarith]
  have hpaid := mul_le_mul_of_nonneg_left (show Real.sqrt w/6≤Real.sqrt (A 3)-Real.sqrt a by linarith) he'
  change e*Real.sqrt (A 3)+3*Real.sqrt y≥(e+3)*Real.sqrt a
  nlinarith only [hpaid,hdrop]

theorem ordinary_pair_bound (w : ℝ) (A : ℕ→ℝ) (h : Areas w A)
    (q : ℝ) (hq : 0≤q)
    (hlocal : ∀ (s t : ℝ),1≤s → s^2≤4/3 → (t=1/3 ∨ 1/2≤t) → t≤1 →
      (A 6≤9/8*w → 1/2≤t → s^2≤5/4) →
      q^2*(t*s^2+1-t)≤(t*s+1-t)^2)
    (i j : ℕ) (hi : 4 ≤ i) (hi' : i < 6) (hj : 6 < j) :
    ((j:ℝ)-6)*Real.sqrt (A i)+(6-(i:ℝ))*Real.sqrt (A j)≥
      (((j:ℝ)-6)+(6-(i:ℝ)))*q*Real.sqrt (A 6) := by
  let d := 6-(i:ℝ)
  let e := (j:ℝ)-6
  have hiR : (i:ℝ)<6 := by exact_mod_cast hi'
  have hjR : (6:ℝ)<j := by exact_mod_cast hj
  have hd : 0<d := by dsimp [d]; linarith
  have he : 0<e := by dsimp [e]; linarith
  have hden : 0<e+d := by positivity
  let t := e/(e+d)
  have ht : 0<t := div_pos he hden
  have htd : t*(e+d)=e := div_mul_cancel₀ _ hden.ne'
  have htd' : (1-t)*(e+d)=d := by nlinarith only [htd]
  have ht' : t≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hcase : t=1/3 ∨ 1/2≤t := by
    by_cases heq:i+j≥12
    · right
      apply (le_div_iff₀ hden).mpr
      have heq' : (12:ℝ)≤(i:ℝ)+(j:ℝ) := by exact_mod_cast heq
      dsimp [d,e]; linarith
    · have hi4:i=4 := by omega
      have hj7:j=7 := by omega
      left
      norm_num [t,d,e,hi4,hj7]
  let a := A 6
  let g := A 6-A 7
  have hlow : a+d*g≤A i := by dsimp [a,d,g]; linarith [h.support i (by omega)]
  have hhigh : a-e*g≤A j := by dsimp [a,e,g]; linarith [h.support j (by omega)]
  have hm : a≤t*A i+(1-t)*A j := by
    apply (mul_le_mul_iff_of_pos_right hden).mp
    calc
      a*(e+d) = e*(a+d*g)+d*(a-e*g) := by ring
      _ ≤ e*A i+d*A j := add_le_add (mul_le_mul_of_nonneg_left hlow he.le)
        (mul_le_mul_of_nonneg_left hhigh hd.le)
      _ = (t*A i+(1-t)*A j)*(e+d) := by
        calc
          e*A i+d*A j=(t*(e+d))*A i+((1-t)*(e+d))*A j := by rw [htd,htd']
          _ = _ := by ring
  have hpair := tight_mix_lower q w a (A i) (A j) t hq h.wpos
    (h.lower j (by omega)) (h.high j (by omega)) (h.low i (by omega) (by omega))
    ((h.upper i hi).trans h.four_cap) ht ht' hm
    (fun s hs hss hcap=>hlocal s t hs hss hcase ht' hcap)
  change e*Real.sqrt (A i)+d*Real.sqrt (A j)≥(e+d)*q*Real.sqrt a
  calc
    (e+d)*q*Real.sqrt a = (q*Real.sqrt a)*(e+d) := by ring
    _ ≤ (t*Real.sqrt (A i)+(1-t)*Real.sqrt (A j))*(e+d) :=
      mul_le_mul_of_nonneg_right hpair hden.le
    _ = e*Real.sqrt (A i)+d*Real.sqrt (A j) := by
      calc
        _ = (t*(e+d))*Real.sqrt (A i)+((1-t)*(e+d))*Real.sqrt (A j) := by ring
        _ = _ := by rw [htd,htd']

#print axioms tight_mix_lower
#print axioms triangle_pair_bound
#print axioms ordinary_pair_bound
end P045
