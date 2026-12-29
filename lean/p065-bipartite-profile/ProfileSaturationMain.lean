import ProfileSaturationRate

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

def saturatedScore (p : ℝ) (m b : ℕ) : ℝ := min ((b:ℝ)*unitRate m p) (F m p b)
def saturatedValues (p : ℝ) (m : ℕ) : List ℝ :=
  (List.range m).map (saturatedScore p m)
def saturatedMaximum (p : ℝ) (m : ℕ) : Option ℝ := (saturatedValues p m).max?

lemma maxValue_of_bounds {k m : ℕ} {p C : ℝ} (hm : m>0) (hp : 1≤p)
    (hu : ∀ a≤k*m,∃ d,candidate p k m a d∧d≤C)
    (hl : ∃ a≤k*m,∀ d,candidate p k m a d→C≤d) :
    maximumValue p k m=some C := by
  obtain ⟨c,hc,_,_⟩ := original_bipartite_maximum (k:=k) hm hp
  have hmax := List.max?_eq_some_iff.mp hc
  have hUpper : c≤C := by
    obtain ⟨a,ha,hmen⟩ := List.mem_filterMap.mp hmax.1
    have ha' : a≤k*m := by have := List.mem_range.mp ha; omega
    have hmin : (values p k m a).min?=some c := by simpa [minimumValue,ha'] using hmen
    obtain ⟨d,hd,hdu⟩ := hu a ha'
    exact ((List.min?_eq_some_iff.mp hmin).2 d (values_iff.mpr hd)).trans hdu
  obtain ⟨a,ha,hl⟩ := hl
  obtain ⟨d,hd,_,_⟩ := native_minimum hm hp ha
  have hmin : (values p k m a).min?=some d := by simpa [minimumValue,ha] using hd
  have hLower : C≤d := hl d (values_iff.mp (List.min?_eq_some_iff.mp hmin).1)
  have hmem : d∈maxValues p k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
  have hdc := hmax.2 d hmem
  rw [le_antisymm hUpper (hLower.trans hdc)] at hc
  exact hc

lemma min_candidate {k m a : ℕ} {p c d : ℝ} (hc : candidate p k m a c)
    (hd : candidate p k m a d) : candidate p k m a (min c d) := by
  rcases le_total c d with h|h
  · simpa [min_eq_left h] using hc
  · simpa [min_eq_right h] using hd

lemma sat_mem {p : ℝ} {m b : ℕ} (hb : b<m) :
    saturatedScore p m b∈saturatedValues p m :=
  List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩

theorem unit_saturation {k m : ℕ} {p : ℝ} (hk : 1≤k) (hm : 2≤m)
    (hcap : m≤k+2) (hp : 1≤p) (hRate : LowRate m p (unitRate m p)) :
    maximumValue p k m=saturatedMaximum p m := by
  have hne : saturatedValues p m≠[] := List.ne_nil_of_mem (sat_mem (p:=p) (show 0<m by omega))
  let C := (saturatedValues p m).max hne
  have hC : saturatedMaximum p m=some C := List.max?_eq_some_max hne
  have hmax := List.max?_eq_some_iff.mp hC
  have hupper (b : ℕ) (hb : b<m) : saturatedScore p m b≤C := hmax.2 _ (sat_mem hb)
  obtain ⟨b,hb,hbC⟩ := List.mem_map.mp hmax.1
  have hb' := List.mem_range.mp hb
  have hpos : 0<C := by
    have h1 : 0<unitRate m p := by
      unfold unitRate F g
      exact Real.rpow_pos_of_pos (by
        have hmR : (2:ℝ)≤m := by exact_mod_cast hm
        nlinarith) _
    have hscore : 0<saturatedScore p m 1 := by
      unfold saturatedScore unitRate at *
      simp only [Nat.cast_one,one_mul,min_self]
      exact h1
    exact hscore.trans_le (hupper 1 (by omega))
  have hb0 : 0<b := by
    by_contra! hh
    have he : b=0 := by omega
    rw [he] at hbC
    simp [saturatedScore,zero_cost hp] at hbC
    linarith
  rw [hC]
  apply maxValue_of_bounds (by omega) hp
  · intro a ha
    let r := a/m
    let z := a%m
    have hs := candidate_single (by omega : m>0) hp ha
    by_cases hz : z=0
    · change candidate p k m a (F m p z) at hs
      rw [hz] at hs
      simp only [Nat.cast_zero,zero_cost hp] at hs
      exact ⟨0,hs,hpos.le⟩
    · by_cases hfit : z≤k-r
      · have hu : candidate p k m a ((z:ℝ)*unitRate m p) := Or.inl (low_unit_candidate hm hp ha hfit)
        have hs' : candidate p k m a (saturatedScore p m z) := min_candidate hu hs
        exact ⟨_,hs',hupper z (Nat.mod_lt a (by omega))⟩
      · have hc := complement_mass (by omega : m>0) ha (show 0<a%m by dsimp [z] at hz; omega)
        have hcfit : (k*m-a)%m≤k-(k*m-a)/m := by
          rw [hc.1,hc.2]
          change m-z≤k-(k-r-1)
          have hr : r<k := by
            change a/m<k
            apply (Nat.div_lt_iff_lt_mul (by omega : m>0)).mpr
            by_contra! h
            have he : a=k*m := by omega
            exact hz (by simp [z,he])
          omega
        have hu : candidate p k m a (((k*m-a)%m:ℕ)*unitRate m p) :=
          Or.inr (low_unit_candidate hm hp (show k*m-a≤k*m by omega) hcfit)
        rw [hc.2] at hu
        change candidate p k m a ((m-z:ℕ)*unitRate m p) at hu
        have hs' : candidate p k m a (F m p (m-z:ℕ)) := by
          rwa [Nat.cast_sub (Nat.mod_lt a (by omega : m>0)).le,symmetry]
        exact ⟨_,min_candidate hu hs',hupper (m-z) (by omega)⟩
  · have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
    exact ⟨b,by omega,fun d hd=>hbC ▸ small_shore_lower hk (by omega) hb0 hb' hRate hd⟩

theorem central_maximum {k m : ℕ} {p : ℝ} (hk : 1≤k) (hm : 2≤m)
    (hp : 1≤p) (hRate : LowRate m p (centerRate m p)) :
    maximumValue p k m=some (F m p (m/2:ℕ)) := by
  let h:=m/2
  have hh : 0<h := by dsimp [h]; omega
  have hhm : h<m := by omega
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk
  apply maxValue_of_bounds (by omega) hp
  · intro a ha
    exact ⟨_,candidate_single (by omega) hp ha,center_upper hm hp (Nat.mod_lt a (by omega)).le⟩
  · refine ⟨h,by omega,?_⟩
    intro d hd
    have hd' := small_shore_lower hk (by omega) hh hhm hRate hd
    change min ((h:ℝ)*centerRate m p) (F m p h)≤d at hd'
    rw [show (h:ℝ)*centerRate m p=F m p h from center_rate_mass hm,min_self] at hd'
    exact hd'

lemma center_sat_maximum {m : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p)
    (hc : centerRate m p≤unitRate m p) :
    saturatedMaximum p m=some (F m p (m/2:ℕ)) := by
  let h:=m/2
  have hhm : h<m := by dsimp [h]; omega
  have hs : F m p h≤(h:ℝ)*unitRate m p := by
    rw [←show (h:ℝ)*centerRate m p=F m p h from center_rate_mass hm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  apply List.max?_eq_some_iff.mpr
  constructor
  · have hmem := sat_mem (p:=p) hhm
    simpa [saturatedScore,min_eq_right hs] using hmem
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact (min_le_right _ _).trans (center_upper hm hp (List.mem_range.mp hb).le)

/-- No condition on the exponent beyond the original finite real p≥1. -/
theorem saturated_maximum {k m : ℕ} {p : ℝ} (hk : 1≤k) (hm : 2≤m)
    (hcap : m≤k+2) (hp : 1≤p) :
    maximumValue p k m=saturatedMaximum p m := by
  rcases le_total (unitRate m p) (centerRate m p) with h|h
  · exact unit_saturation hk hm hcap hp (unit_phase_rate hm hp h)
  · rw [central_maximum hk hm hp (center_phase_rate hm hp h),center_sat_maximum hm hp h]

theorem low_power_phase {k m : ℕ} {p : ℝ} (hk : 1≤k) (hm : 2≤m)
    (hp : 1≤p) (h : centerRate m p≤unitRate m p) :
    maximumValue p k m=some (F m p (m/2:ℕ)) :=
  central_maximum hk hm hp (center_phase_rate hm hp h)

#print axioms saturated_maximum
#print axioms low_power_phase
end
end SparsePartition.RealPower
