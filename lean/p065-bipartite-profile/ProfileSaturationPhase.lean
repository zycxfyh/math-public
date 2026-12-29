import ProfileSaturationCrossing

namespace SparsePartition.RealPower
noncomputable section

def halfUp (m:ℕ) : ℕ := m-m/2

lemma halfUp_spec {m : ℕ} (hm : 2≤m) :
    m/2≤halfUp m ∧ 0<halfUp m ∧ halfUp m<m := by
  unfold halfUp
  omega

lemma halfUp_cost {m : ℕ} {p : ℝ} :
    F m p (halfUp m)=F m p (m/2:ℕ) := by
  unfold halfUp
  rw [Nat.cast_sub (show m/2≤m by omega),symmetry]

theorem center_eq_iff {m b : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p) (hb : b≤m) :
    F m p b=F m p (m/2:ℕ) ↔ b=m/2 ∨ b=halfUp m := by
  constructor
  · intro he
    by_cases h : b≤m/2
    · left
      by_contra hn
      have hlt : b<m/2 := by omega
      have hs := low_strict (m:=(m:ℝ)) (x:=b) (y:=(m/2:ℕ)) hp
        (by positivity) (by exact_mod_cast hlt) (by exact_mod_cast (show 2*(m/2)≤m by omega))
      exact (ne_of_lt hs) he
    · right
      unfold halfUp
      by_contra hn
      have hlt : m-b<m/2 := by omega
      have hs := low_strict (m:=(m:ℝ)) (x:=(m-b:ℕ)) (y:=(m/2:ℕ)) hp
        (by positivity) (by exact_mod_cast hlt) (by exact_mod_cast (show 2*(m/2)≤m by omega))
      rw [Nat.cast_sub hb,symmetry] at hs
      exact (ne_of_lt hs) he
  · rintro (rfl|rfl)
    · rfl
    · exact halfUp_cost

/-- Even in the nonsaturated range, this sufficient phase is sharp on its low side. -/
theorem all_k_ceiling {m k : ℕ} {p : ℝ} (hm : 2≤m) (hk : 1≤k) (hp : 1≤p)
    (hc : F m p (m/2:ℕ)≤(halfUp m:ℝ)*unitRate m p) :
    maximumValue p k m=some (F m p (m/2:ℕ)) := by
  rcases le_total (centerRate m p) (unitRate m p) with h|h
  · exact low_power_phase hk hm hp h
  have hRate := unit_phase_rate hm hp h
  obtain ⟨_,ht0,htm⟩ := halfUp_spec hm
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
  apply maxValue_of_bounds (by omega) hp
  · intro a ha
    exact ⟨_,candidate_single (by omega) hp ha,center_upper hm hp (Nat.mod_lt a (by omega)).le⟩
  · refine ⟨halfUp m,by omega,?_⟩
    intro d hd
    have h := small_shore_lower hk (by omega) ht0 htm hRate hd
    rw [halfUp_cost,min_eq_right hc] at h
    exact h

theorem saturated_ceiling_iff {m k : ℕ} {p : ℝ} (hm : 2≤m) (hk : 1≤k)
    (hcap : m≤k+2) (hp : 1≤p) :
    maximumValue p k m=some (F m p (m/2:ℕ)) ↔
      F m p (m/2:ℕ)≤(halfUp m:ℝ)*unitRate m p := by
  constructor
  · intro he
    rw [saturated_maximum hk hm hcap hp] at he
    obtain ⟨b,hb,hval⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp he).1
    have hb' := List.mem_range.mp hb
    have h1 : F m p (m/2:ℕ)≤F m p b := hval ▸ min_le_right ((b:ℝ)*unitRate m p) (F m p b)
    have h2 : F m p b≤F m p (m/2:ℕ) := center_upper hm hp hb'.le
    have hEq := le_antisymm h2 h1
    have hbt : b≤halfUp m := by
      rcases (center_eq_iff hm hp hb'.le).mp hEq with heq|heq
      · rw [heq]; exact (halfUp_spec hm).1
      · rw [heq]
    have hbw : F m p (m/2:ℕ)≤(b:ℝ)*unitRate m p := hval ▸ min_le_left _ _
    exact hbw.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbt) (unit_nonneg m p hm))
  · exact all_k_ceiling hm hk hp

/-- Closed real exponent threshold for the pure-bin ceiling in the saturated
    regime. The denominator is strictly positive for m≥4. -/
def ceilingThreshold (m:ℕ) : ℝ :=
  Real.log (halfUp m) / Real.log (g m (m/2:ℕ)/g m 1)

theorem ceiling_threshold_iff {m : ℕ} {p : ℝ} (hm : 4≤m) :
    F m p (m/2:ℕ)≤(halfUp m:ℝ)*unitRate m p ↔ p≤ceilingThreshold m := by
  let h:=m/2
  let r:=g m h/g m 1
  have hm' : (4:ℝ)≤m := by exact_mod_cast hm
  have hh : (1:ℝ)<h := by exact_mod_cast (show 1<h by dsimp [h]; omega)
  have hh2 : 2*(h:ℝ)≤m := by exact_mod_cast (show 2*h≤m by dsimp [h]; omega)
  have g1 : 0<g m 1 := g_positive (by norm_num) (by linarith)
  have gh : g m 1<g m h := g_strict_mono hh hh2
  have gH : 0<g m h := g1.trans gh
  have hr : 1<r := (lt_div_iff₀ g1).mpr (by simpa using gh)
  have hr0 : 0<r := by linarith
  have hu : 0<unitRate m p := Real.rpow_pos_of_pos g1 p
  have heq : F m p h=r^p*unitRate m p := by
    unfold r unitRate F
    rw [Real.div_rpow gH.le g1.le]
    have : g m 1 ^ p≠0 := (Real.rpow_pos_of_pos g1 p).ne'
    field_simp
  have hT : 0<(halfUp m:ℝ) := by exact_mod_cast (halfUp_spec (by omega : 2≤m)).2.1
  change F m p h≤(halfUp m:ℝ)*unitRate m p ↔ p≤Real.log (halfUp m)/Real.log r
  rw [heq,mul_le_mul_iff_left₀ hu,←Real.log_le_log_iff (Real.rpow_pos_of_pos hr0 _) hT,Real.log_rpow hr0]
  exact (le_div_iff₀ (Real.log_pos hr)).symm

theorem saturated_threshold {m k : ℕ} {p : ℝ} (hm : 4≤m) (hk : 1≤k)
    (hcap : m≤k+2) (hp : 1≤p) :
    maximumValue p k m=some (F m p (m/2:ℕ)) ↔ p≤ceilingThreshold m :=
  (saturated_ceiling_iff (by omega) hk hcap hp).trans (ceiling_threshold_iff hm)

#print axioms all_k_ceiling
#print axioms saturated_ceiling_iff
#print axioms saturated_threshold
end
end SparsePartition.RealPower
