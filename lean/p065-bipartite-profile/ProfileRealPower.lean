import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace SparsePartition.RealPower
noncomputable section
open Set

def g (m x : ℝ) : ℝ := x * (m - x)
def F (m p x : ℝ) : ℝ := g m x ^ p
def D (m p x : ℝ) : ℝ := (m - 2*x) * p * g m x ^ (p-1)
def Q (m p x : ℝ) : ℝ := (p-1)*m^2 - (4*p-2)*g m x
def DD (m p x : ℝ) : ℝ := p * g m x ^ (p-2) * Q m p x

theorem g_deriv (m x : ℝ) : HasDerivAt (g m) (m-2*x) x := by
  convert (hasDerivAt_id x).mul ((hasDerivAt_const x m).sub (hasDerivAt_id x)) using 1
  · funext y; rfl
  · change m-2*x = 1*(m-x)+x*(0-1)
    ring

theorem first_deriv {m p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (F m p) (D m p x) x := by
  change HasDerivAt (fun y : ℝ => g m y ^ p) ((m-2*x)*p*g m x ^ (p-1)) x
  exact (g_deriv m x).rpow_const (p:=p) (Or.inr hp)

lemma g_positive {m x : ℝ} (hx : 0 < x) (hxm : 2*x < m) : 0 < g m x := by
  unfold g
  exact mul_pos hx (by linarith)

lemma g_mono {m x y : ℝ} (hxy : x ≤ y) (hy : 2*y ≤ m) :
    g m x ≤ g m y := by
  have h : 0 ≤ (y-x)*(m-x-y) := mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
  unfold g
  nlinarith only [h]

lemma g_strict_mono {m x y : ℝ} (hxy : x < y) (hy : 2*y ≤ m) :
    g m x < g m y := by
  have h : 0 < (y-x)*(m-x-y) := mul_pos (sub_pos.mpr hxy) (by linarith)
  unfold g
  nlinarith only [h]

theorem second_deriv {m p x : ℝ} (hx : 0 < x) (hxm : 2*x < m) :
    HasDerivAt (D m p) (DD m p x) x := by
  have hg := g_positive hx hxm
  have ha : HasDerivAt (fun y : ℝ => (m-2*y)*p) (-2*p) x := by
    convert ((hasDerivAt_const x m).sub ((hasDerivAt_id x).const_mul (2:ℝ))).mul_const p using 1 <;>
      simp <;> ring
  have hb := (g_deriv m x).rpow_const (p:=p-1) (Or.inl (ne_of_gt hg))
  have hpow : g m x ^ (p-1) = g m x ^ (p-2) * g m x := by
    calc
      g m x ^ (p-1) = g m x ^ ((p-2)+1) := by congr 1 <;> ring
      _ = g m x ^ (p-2) * g m x := by rw [Real.rpow_add hg, Real.rpow_one]
  have hp_sub : p-1-1 = p-2 := by ring
  rw [hp_sub] at hb
  convert ha.mul hb using 1 <;> try rfl
  simp only [DD,Q,D,hpow]
  unfold g
  ring

lemma Q_anti {m p x y : ℝ} (hp : 1 ≤ p) (hxy : x ≤ y) (hy : 2*y ≤ m) :
    Q m p y ≤ Q m p x := by
  have h := mul_le_mul_of_nonneg_left (g_mono hxy hy) (show 0 ≤ 4*p-2 by linarith)
  unfold Q
  linarith only [h]

lemma DD_factor_pos {m p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hxm : 2*x < m) :
    0 < p * g m x ^ (p-2) :=
  mul_pos (by linarith) (Real.rpow_pos_of_pos (g_positive hx hxm) _)

lemma dd_nonpos_imp {m p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hxm : 2*x < m)
    (h : DD m p x ≤ 0) : Q m p x ≤ 0 := by
  by_contra! hq
  exact (not_lt_of_ge h) (mul_pos (DD_factor_pos hp hx hxm) hq)

lemma dd_nonpos_of_Q {m p x : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hxm : 2*x < m)
    (h : Q m p x ≤ 0) : DD m p x ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (le_of_lt (DD_factor_pos hp hx hxm)) h

-- Rather than select a location of the continuous/discrete maximum, only the
-- exact implication needed by the quota exchange is proved.
theorem first_nonincrease_propagates {m p u v w : ℝ} (hp : 1 ≤ p)
    (hu : 0 < u) (huv : u < v) (hvw : v ≤ w) (hw : 2*w < m)
    (hdrop : D m p v ≤ D m p u) : D m p w ≤ D m p v := by
  rcases eq_or_lt_of_le hvw with rfl|hvw
  · exact le_rfl
  have mvt : ∀ a b : ℝ, 0 < a → a < b → 2*b < m →
      ∃ c ∈ Ioo a b, DD m p c = (D m p b - D m p a)/(b-a) := by
    intro a b ha hab hb
    have hc : ContinuousOn (D m p) (Icc a b) := by
      intro x hx
      exact (second_deriv (m:=m) (p:=p) (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    exact exists_hasDerivAt_eq_slope (D m p) (DD m p) hab hc
      (fun x hx => second_deriv (m:=m) (p:=p) (by linarith [hx.1]) (by linarith [hx.2]))
  obtain ⟨z,hz,hze⟩ := mvt u v hu huv (by linarith)
  have hz0 : DD m p z ≤ 0 := by
    rw [hze]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdrop) (by linarith)
  have hzQ := dd_nonpos_imp hp (by linarith [hz.1]) (by linarith [hz.2]) hz0
  obtain ⟨t,ht,hte⟩ := mvt v w (by linarith) hvw hw
  have htQ : Q m p t ≤ 0 :=
    (Q_anti hp (by linarith [hz.2,ht.1]) (by linarith [ht.2])).trans hzQ
  have htn := dd_nonpos_of_Q hp (by linarith [ht.1]) (by linarith [ht.2]) htQ
  rw [hte] at htn
  have ht' := (div_le_iff₀ (sub_pos.mpr hvw)).mp htn
  linarith

def delta (m p : ℝ) (i : ℕ) : ℝ := F m p ((i:ℝ)+1) - F m p i

theorem slope_witness {m p : ℝ} (hp : 1 ≤ p) (i : ℕ) :
    ∃ c ∈ Ioo (i:ℝ) ((i:ℝ)+1), D m p c = delta m p i := by
  have hc : ContinuousOn (F m p) (Icc (i:ℝ) ((i:ℝ)+1)) := by
    intro x _
    exact (first_deriv (m:=m) hp x).continuousAt.continuousWithinAt
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope (F m p) (D m p)
    (by linarith : (i:ℝ)<(i:ℝ)+1) hc (fun x _ => first_deriv hp x)
  refine ⟨c,hc',?_⟩
  simpa [delta] using he

theorem delta_nonincrease_propagates {m p : ℝ} (hp : 1 ≤ p)
    {i j l : ℕ} (hij : i<j) (hjl : j≤l)
    (hl : 2*((l:ℝ)+1)≤m)
    (h : delta m p j≤delta m p i) : delta m p l≤delta m p j := by
  rcases eq_or_lt_of_le hjl with rfl|hjl
  · exact le_rfl
  obtain ⟨u,hu,he⟩ := slope_witness (m:=m) hp i
  obtain ⟨v,hv,hf⟩ := slope_witness (m:=m) hp j
  obtain ⟨w,hw,hg⟩ := slope_witness (m:=m) hp l
  have hij' : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show i+1≤j by omega)
  have hjl' : (j:ℝ)+1≤(l:ℝ) := by exact_mod_cast (show j+1≤l by omega)
  have h0 : 0≤(i:ℝ) := by positivity
  rw [←he,←hf] at h
  rw [←hg,←hf]
  exact first_nonincrease_propagates hp (by linarith [hu.1]) (by linarith [hu.2,hv.1])
    (by linarith [hv.2,hw.1]) (by linarith [hw.2]) h

lemma zero_cost {p : ℝ} (hp : 1≤p) (m : ℝ) : F m p 0=0 := by
  simp [F,g,Real.zero_rpow (show p≠0 by linarith)]

lemma symmetry (m p x : ℝ) : F m p (m-x)=F m p x := by
  unfold F
  congr 1
  unfold g
  ring

lemma low_strict {m p x y : ℝ} (hp : 1≤p) (hx : 0≤x) (hxy : x<y) (hy : 2*y≤m) :
    F m p x < F m p y :=
  Real.rpow_lt_rpow (mul_nonneg hx (by linarith)) (g_strict_mono hxy hy) (by linarith)

lemma center_nonincrease {m z : ℕ} (p : ℝ) (hp : 1≤p) (hz : 2*z≤m)
    (hz' : m<2*(z+1)) (hm : z+1≤m) : delta m p z≤0 := by
  have hz₀ : (z:ℝ)≥0 := by positivity
  have hm' : (z:ℝ)+1≤m := by exact_mod_cast hm
  have hz₁ : (m:ℝ)≤2*(z:ℝ)+1 := by exact_mod_cast (show m≤2*z+1 by omega)
  have h₀ : 0≤g m ((z:ℝ)+1) := mul_nonneg (by linarith) (by linarith)
  have h₁ : g m ((z:ℝ)+1)≤g m z := by unfold g; nlinarith only [hz₁]
  unfold delta F
  exact sub_nonpos.mpr (Real.rpow_le_rpow h₀ h₁ (by linarith))

-- Contradicts minima with three independent low coordinates x,y,z, with
-- z largest. hIn derives from objective minimality; hOut derives from
-- maximal square-sum tie-break for the opposite exchange.
theorem forbid_three_low {m x y z : ℕ} {p : ℝ}
    (hp : 1≤p) (hm : m>0) (hxy : x+2≤y) (hyz : y≤z) (hz : 2*z≤m)
    (hIn : F m p x + F m p y ≤ F m p ((x:ℝ)+1) + F m p (y-1:ℕ))
    (hOut : F m p y + F m p z < F m p (y-1:ℕ) + F m p ((z:ℝ)+1)) :
    False := by
  have hy0 : y>0 := by omega
  have hyc : ((y-1:ℕ):ℝ)+1=y := by exact_mod_cast (show y-1+1=y by omega)
  have hD : delta m p (y-1)≤delta m p x := by
    unfold delta; rw [hyc]; linarith
  have hOutD : delta m p (y-1)<delta m p z := by
    unfold delta; rw [hyc]; linarith
  by_cases hz' : 2*(z+1)≤m
  · have hle : 2*((z:ℝ)+1)≤m := by exact_mod_cast hz'
    exact (not_lt_of_ge (delta_nonincrease_propagates hp
      (show x<y-1 by omega) (show y-1≤z by omega) hle hD)) hOutD
  · have hzpos : z+1≤m := by omega
    have hh := center_nonincrease p hp hz (by omega) hzpos
    have hylo : 2*(y:ℝ)≤m := by exact_mod_cast (show 2*y≤m by omega)
    have hya : 0≤((y-1:ℕ):ℝ) := by positivity
    have hyb : ((y-1:ℕ):ℝ)<(y:ℝ) := by linarith
    have hpos : 0<delta m p (y-1) := by
      unfold delta; rw [hyc]
      exact sub_pos.mpr (low_strict hp hya hyb hylo)
    linarith

#print axioms delta_nonincrease_propagates
#print axioms forbid_three_low
end
end SparsePartition.RealPower
