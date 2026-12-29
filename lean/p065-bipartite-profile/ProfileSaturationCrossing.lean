import ProfileSaturationMain

namespace SparsePartition.RealPower
noncomputable section

lemma after_center_antitone {m x y : ℕ} {p : ℝ} (hp : 1≤p)
    (hx : m/2≤x) (hxy : x≤y) (hym : y≤m) : F m p y≤F m p x := by
  rcases lt_or_eq_of_le hxy with hlt|rfl
  · have hsum : (m:ℝ)≤(x:ℝ)+y := by exact_mod_cast (show m≤x+y by omega)
    have hgap : 0≤(y:ℝ)-x := sub_nonneg.mpr (by exact_mod_cast hxy)
    have hprod := mul_nonneg hgap (show 0≤(x:ℝ)+y-m by linarith)
    have hgm : g m y≤g m x := by unfold g; nlinarith only [hprod]
    have hgn : 0≤g m y := by unfold g; exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hym))
    exact Real.rpow_le_rpow hgn hgm (by linarith)
  · exact le_rfl

theorem unit_phase_crossing {m : ℕ} {p : ℝ} (hm : 2≤m) (hp : 1≤p)
    (hRate : LowRate m p (unitRate m p)) :
    ∃ t : ℕ, m/2≤t ∧ t<m ∧ (t:ℝ)*unitRate m p≤F m p t ∧
      (∀ b, m/2≤b→b<m→((b:ℝ)*unitRate m p≤F m p b ↔ b≤t)) ∧
      saturatedMaximum p m=some (max (saturatedScore p m t)
        (saturatedScore p m (min (t+1) (m-1)))) := by
  classical
  let h:=m/2
  let w:=unitRate m p
  let S:Finset ℕ := (Finset.range m).filter (fun b=>h≤b∧(b:ℝ)*w≤F m p b)
  have hh : h<m := by dsimp [h]; omega
  have hP : (h:ℝ)*w≤F m p h := hRate h (by dsimp [h]; omega)
  have hmem : h∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh,le_rfl,hP⟩
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image S id ⟨h,hmem⟩
  have htm := Finset.mem_filter.mp ht
  have htm' : t<m := Finset.mem_range.mp htm.1
  have htt : h≤t := htm.2.1
  have hPt := htm.2.2
  have hw : 0≤w := unit_nonneg m p hm
  have hbiff (b:ℕ) (hb : h≤b) (hbm:b<m) : (b:ℝ)*w≤F m p b ↔ b≤t := by
    constructor
    · intro hp'
      exact hmax b (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbm,hb,hp'⟩)
    · intro hbt
      have hbw : (b:ℝ)*w≤(t:ℝ)*w := mul_le_mul_of_nonneg_right (by exact_mod_cast hbt) hw
      exact (hbw.trans hPt).trans (after_center_antitone hp hb hbt htm'.le)
  let u:=min (t+1) (m-1)
  have hum : u<m := by dsimp [u]; omega
  have hut : t≤u := by dsimp [u]; omega
  have hst : saturatedScore p m t=(t:ℝ)*w := min_eq_left hPt
  have hall (b:ℕ) (hb:b<m) :
      saturatedScore p m b≤max (saturatedScore p m t) (saturatedScore p m u) := by
    by_cases hbt : b≤t
    · have hbw : (b:ℝ)*w≤(t:ℝ)*w := mul_le_mul_of_nonneg_right (by exact_mod_cast hbt) hw
      have hle : saturatedScore p m b≤saturatedScore p m t := by
        rw [hst]
        exact (min_le_left _ _).trans hbw
      exact hle.trans (le_max_left _ _)
    · have hu : u=t+1 := by dsimp [u]; omega
      have hPfalse : ¬((u:ℝ)*w≤F m p u) := by
        intro hp'
        have := (hbiff u (by omega) hum).mp hp'
        omega
      have hsu : saturatedScore p m u=F m p u := min_eq_right (le_of_lt (lt_of_not_ge hPfalse))
      have hle : saturatedScore p m b≤saturatedScore p m u := by
        rw [hsu]
        exact (min_le_right _ _).trans (after_center_antitone hp (by omega) (by omega) hb.le)
      exact hle.trans (le_max_right _ _)
  refine ⟨t,htt,htm',hPt,hbiff,?_⟩
  change saturatedMaximum p m=some (max (saturatedScore p m t) (saturatedScore p m u))
  apply List.max?_eq_some_iff.mpr
  constructor
  · rcases le_total (saturatedScore p m t) (saturatedScore p m u) with h|h
    · simpa [max_eq_right h] using sat_mem (p:=p) hum
    · simpa [max_eq_left h] using sat_mem (p:=p) htm'
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact hall b (List.mem_range.mp hb)

end

def saturatedScoreNat (p m b : ℕ) : ℕ := min (b*FNat m p 1) (FNat m p b)
def saturatedNat (p m : ℕ) : Option ℕ := ((List.range m).map (saturatedScoreNat p m)).max?

lemma saturatedScoreNat_cast {p m b : ℕ} (hm : m>0) (hb : b≤m) :
    (↑(saturatedScoreNat p m b):ℝ)=saturatedScore p m b := by
  unfold saturatedScoreNat saturatedScore unitRate
  rw [Nat.cast_min,Nat.cast_mul,FNat_cast (show 1≤m by omega),FNat_cast hb,Nat.cast_one]

theorem saturatedNat_cast (p m : ℕ) (hm : m>0) :
    saturatedMaximum p m=(saturatedNat p m).map (fun n:ℕ=>(n:ℝ)) := by
  have h : ((List.range m).map (saturatedScoreNat p m)).map (fun n:ℕ=>(n:ℝ)) =
      saturatedValues p m := by
    unfold saturatedValues
    rw [List.map_map]
    apply List.map_congr_left
    intro b hb
    exact saturatedScoreNat_cast hm (List.mem_range.mp hb).le
  unfold saturatedMaximum saturatedNat
  rw [←h,max_cast]

theorem saturated_integer {p k m : ℕ} (hk : 1≤k) (hm : 2≤m) (hc : m≤k+2) (hp : 1≤p) :
    maximumNat p k m=saturatedNat p m := by
  have h := saturated_maximum hk hm hc (p:=(p:ℝ)) (by exact_mod_cast hp)
  rw [maximumNat_cast p k m (by omega),saturatedNat_cast p m (by omega)] at h
  cases ha : maximumNat p k m <;> cases hb : saturatedNat p m <;> simp_all
  all_goals exact_mod_cast h

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
-- New exact controls, evaluated by the Lean kernel; not a general-size proof.
example : saturatedNat 2 10=some 486 := by decide
example : saturatedNat 2 4=some 16 := by decide
example : saturatedNat 2 26=some 12500 := by decide
example : maximumNat 2 8 10=some 486 := by decide
example : maximumNat 2 7 10≠some 486 := by decide

#print axioms unit_phase_crossing
#print axioms saturated_integer
end SparsePartition.RealPower
