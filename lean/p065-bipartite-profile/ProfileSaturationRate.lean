import ProfileSaturationRows

namespace SparsePartition.RealPower
noncomputable section
open Set

def rho (m p x : ℝ) : ℝ := x^(p-1)*(m-x)^p
def rhoBracket (m p x : ℝ) : ℝ := (p-1)*m-(2*p-1)*x
def rhoD (m p x : ℝ) : ℝ := x^(p-2)*(m-x)^(p-1)*rhoBracket m p x

lemma rho_factor {m p x : ℝ} (hx : 0<x) (hxm : x<m) :
    F m p x=x*rho m p x := by
  have hpow : x^p = x^(p-1)*x := by
    calc
      x^p=x^((p-1)+1) := by congr 1; ring
      _=x^(p-1)*x := by rw [Real.rpow_add hx,Real.rpow_one]
  unfold F g rho
  rw [Real.mul_rpow hx.le (by linarith),hpow]
  ring

lemma rho_deriv {m p x : ℝ} (hx : 0<x) (hxm : x<m) :
    HasDerivAt (rho m p) (rhoD m p x) x := by
  have hpos : 0<m-x := by linarith
  have ha := Real.hasDerivAt_rpow_const (x:=x) (p:=p-1) (Or.inl hx.ne')
  have hb0 : HasDerivAt (fun y:ℝ=>m-y) (-1) x := by
    convert (hasDerivAt_const x m).sub (hasDerivAt_id x) using 1 <;> try rfl
    norm_num
  have hb := hb0.rpow_const (p:=p) (Or.inl hpos.ne')
  have h1 : x^(p-1)=x^(p-2)*x := by
    calc
      x^(p-1)=x^((p-2)+1) := by congr 1; ring
      _=x^(p-2)*x := by rw [Real.rpow_add hx,Real.rpow_one]
  have h2 : (m-x)^p=(m-x)^(p-1)*(m-x) := by
    calc
      (m-x)^p=(m-x)^((p-1)+1) := by congr 1; ring
      _=(m-x)^(p-1)*(m-x) := by rw [Real.rpow_add hpos,Real.rpow_one]
  have he : p-1-1=p-2 := by ring
  rw [he] at ha
  convert ha.mul hb using 1 <;> try rfl
  simp only [rhoD,rhoBracket,h1,h2]
  ring

lemma rhoD_prefactor_pos {m p x : ℝ} (hx : 0<x) (hxm : x<m) :
    0<x^(p-2)*(m-x)^(p-1) :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (by linarith) _)

lemma rhoBracket_anti {m p x y : ℝ} (hp : 1≤p) (hxy : x≤y) :
    rhoBracket m p y≤rhoBracket m p x := by
  have h := mul_le_mul_of_nonneg_left hxy (show 0≤2*p-1 by linarith)
  unfold rhoBracket
  linarith

theorem rho_no_valley {m p a x b : ℝ}
    (hp : 1≤p) (ha : 0<a) (hax : a≤x) (hxb : x≤b) (hb : b<m) :
    min (rho m p a) (rho m p b)≤rho m p x := by
  rcases eq_or_lt_of_le hax with rfl|hax
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hxb with rfl|hxb
  · exact min_le_right _ _
  by_contra! hbad
  have hleft : rho m p x<rho m p a := hbad.trans_le (min_le_left _ _)
  have hright : rho m p x<rho m p b := hbad.trans_le (min_le_right _ _)
  have mvt : ∀ u v : ℝ, 0<u→u<v→v<m→
      ∃ c∈Ioo u v,rhoD m p c=(rho m p v-rho m p u)/(v-u) := by
    intro u v hu huv hv
    apply exists_hasDerivAt_eq_slope (rho m p) (rhoD m p) huv
    · intro y hy
      exact (rho_deriv (m:=m) (p:=p) (by linarith [hy.1]) (by linarith [hy.2])).continuousAt.continuousWithinAt
    · intro y hy
      exact rho_deriv (by linarith [hy.1]) (by linarith [hy.2])
  obtain ⟨u,hu,he⟩ := mvt a x ha hax (by linarith)
  obtain ⟨v,hv,hf⟩ := mvt x b (by linarith) hxb hb
  have hdu : rhoD m p u<0 := by rw [he]; exact div_neg_of_neg_of_pos (sub_neg.mpr hleft) (by linarith)
  have hdv : 0<rhoD m p v := by rw [hf]; exact div_pos (sub_pos.mpr hright) (by linarith)
  have hbu : rhoBracket m p u<0 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (rhoD_prefactor_pos (p:=p) (by linarith [hu.1]) (by linarith [hu.2])).le hn)) hdu
  have hbv := (rhoBracket_anti hp (show u≤v by linarith [hu.2,hv.1])).trans hbu.le
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (rhoD_prefactor_pos (p:=p) (by linarith [hv.1]) (by linarith [hv.2])).le hbv)) hdv

def centerRate (m : ℕ) (p : ℝ) : ℝ := F m p (m/2:ℕ)/(m/2:ℕ)

lemma unit_nonneg (m : ℕ) (p : ℝ) (hm : 2≤m) : 0≤unitRate m p := by
  unfold unitRate F g
  exact Real.rpow_nonneg (by
    have h : (2:ℝ)≤m := by exact_mod_cast hm
    linarith) _

theorem endpoint_rate_bound {m : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p) :
    LowRate m p (min (unitRate m p) (centerRate m p)) := by
  let h := m/2
  have hh : 1≤h := by dsimp [h]; omega
  have hh2 : 2*h≤m := by dsimp [h]; omega
  have hhm : h<m := by omega
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hhR : (1:ℝ)≤h := by exact_mod_cast hh
  have hhmR : (h:ℝ)<m := by exact_mod_cast hhm
  have hF1 : unitRate m p=rho m p 1 := by
    unfold unitRate
    rw [rho_factor (m:=m) (p:=p) (x:=1) (by norm_num) (by linarith)]
    simp
  have hFh : centerRate m p=rho m p h := by
    unfold centerRate
    change F m p h/(h:ℝ)=rho m p h
    rw [rho_factor (m:=m) (p:=p) (x:=h) (by linarith) hhmR]
    field_simp
  intro x hx
  by_cases hz : x=0
  · simp [hz,zero_cost hp]
  have hxh : x≤h := by dsimp [h]; omega
  have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
  have hxhR : (x:ℝ)≤h := by exact_mod_cast hxh
  have hval := rho_no_valley hp (show (0:ℝ)<1 by norm_num) hxR hxhR hhmR
  rw [hF1,hFh,rho_factor (m:=m) (p:=p) (x:=x) (by linarith) (by linarith)]
  exact mul_le_mul_of_nonneg_left hval (by positivity)

theorem unit_phase_rate {m : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p)
    (h : unitRate m p≤centerRate m p) : LowRate m p (unitRate m p) := by
  simpa [min_eq_left h] using endpoint_rate_bound hm hp

theorem center_phase_rate {m : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p)
    (h : centerRate m p≤unitRate m p) : LowRate m p (centerRate m p) := by
  simpa [min_eq_right h] using endpoint_rate_bound hm hp

/-- A finite integer shore has largest F at floor(m/2). -/
theorem center_upper {m b : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p) (hb : b≤m) :
    F m p b≤F m p (m/2:ℕ) := by
  let h := m/2
  have hh : 2*h≤m := by dsimp [h]; omega
  have hmono (a : ℕ) (ha : a≤h) : F m p a≤F m p h := by
    rcases lt_or_eq_of_le ha with hlt|rfl
    · exact (low_strict hp (by positivity) (by exact_mod_cast hlt) (by exact_mod_cast hh)).le
    · rfl
  by_cases hbh : b≤h
  · exact hmono b hbh
  · have hmb : m-b≤h := by dsimp [h] at *; omega
    have hc := hmono (m-b) hmb
    rw [Nat.cast_sub hb,symmetry] at hc
    exact hc

lemma center_rate_mass {m : ℕ} {p : ℝ} (hm : 2≤m) :
    (m/2:ℕ)*centerRate m p=F m p (m/2:ℕ) := by
  unfold centerRate
  have h : (0:ℝ)<(m/2:ℕ) := by exact_mod_cast (show 0<m/2 by omega)
  field_simp

#print axioms rho_no_valley
#print axioms endpoint_rate_bound
#print axioms center_upper
end
end SparsePartition.RealPower
