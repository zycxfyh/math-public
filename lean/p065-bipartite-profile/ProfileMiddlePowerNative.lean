import ProfileMiddlePowerSelection
import ProfileRealPowerNorm

namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

private lemma middle_center_div {h : ℕ} (hh : 0<h) : 3*h/(2*h)=1 :=
  div_exact (show 0<2*h by omega) (show h<2*h by omega) (show 3*h=1*(2*h)+h by omega)

/-- The actual existing row candidate formula at m=2h and
a=3h reduces exactly to the two-coordinate pair, reflected
to its smaller coordinate z<=floor(h/2). No new graph enumeration. -/
theorem middle_center_candidates {h : ℕ} {p c : ℝ} (hh : 0<h) :
    candidate p 3 (2*h) (3*h) c ↔ ∃ z≤h/2, c=middlePair h p z := by
  have hd := middle_center_div hh
  have hback : 3*(2*h)-3*h=3*h := by omega
  unfold candidate
  rw [hback]
  simp only [or_self]
  unfold lowCandidate
  constructor
  · intro H
    rcases H with ⟨hm,_⟩|⟨z,d,e,hrow,hcost⟩
    · omega
    · unfold rowOK at hrow
      rw [hd] at hrow
      change (1:ℕ)<3 ∧ 2*z≤2*h ∧ 2*d≤2*h ∧ (e>0→2*(d+1)≤2*h) ∧
        ((1:ℕ)=0→d=0∧e=0) ∧ ((0:ℕ)<1→e<1) ∧
        3*h=1*(2*h)+z+1*d+e ∧ z+1*d+e<2*h at hrow
      obtain ⟨_,hz,hD,_,_,hE,hMass,_⟩ := hrow
      have he : e=0 := by have := hE (by omega); omega
      subst e
      have hsum : z+d=h := by omega
      unfold rowCost at hcost
      rw [hd] at hcost
      norm_num at hcost
      have hc : c=F (2*(h:ℝ)) p z+F (2*(h:ℝ)) p d := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using hcost
      by_cases hsmall : z≤h/2
      · refine ⟨z,hsmall,?_⟩
        have hdz : d=h-z := by omega
        rw [hdz,Nat.cast_sub (show z≤h by omega)] at hc
        simpa [middlePair] using hc
      · refine ⟨d,by omega,?_⟩
        have hzd : z=h-d := by omega
        rw [hzd,Nat.cast_sub (show d≤h by omega),add_comm] at hc
        simpa [middlePair] using hc
  · rintro ⟨z,hz,rfl⟩
    right
    refine ⟨z,h-z,0,?_,?_⟩
    · unfold rowOK
      rw [hd]
      change (1:ℕ)<3 ∧ 2*z≤2*h ∧ 2*(h-z)≤2*h ∧
        ((0:ℕ)>0→2*(h-z+1)≤2*h) ∧
        ((1:ℕ)=0→h-z=0∧(0:ℕ)=0) ∧ ((0:ℕ)<1→(0:ℕ)<1) ∧
        3*h=1*(2*h)+z+1*(h-z)+0 ∧ z+1*(h-z)+0<2*h
      omega
    · unfold rowCost
      rw [hd]
      norm_num [middlePair,Nat.cast_mul,Nat.cast_sub (show z≤h by omega)]

/-- Exact original finite minimizer equivalence, not merely an
asymptotic or a condition on an artificial pair problem. -/
theorem middle_center_minimum_iff {h z : ℕ} {p : ℝ}
    (hh : 0<h) (hp : 0<p) (hz : z≤h/2) :
    minimumValue p 3 (2*h) (3*h)=some (middlePair h p z) ↔
    middleThresholdCondition h p z := by
  unfold minimumValue
  rw [if_pos (show 3*h≤3*(2*h) by omega),List.min?_eq_some_iff]
  constructor
  · intro H
    apply (middlePair_minimal_iff hp hz).mp
    intro y hy
    exact H.2 _ (values_iff.mpr ((middle_center_candidates hh).mpr ⟨y,hy,rfl⟩))
  · intro H
    refine ⟨values_iff.mpr ((middle_center_candidates hh).mpr ⟨z,hz,rfl⟩),?_⟩
    intro d hd
    obtain ⟨y,hy,rfl⟩ := (middle_center_candidates hh).mp (values_iff.mp hd)
    exact (middlePair_minimal_iff hp hz).mpr H y hy

/-- The exact pair minimum is attained on the actual complete
central shore graph and bounds every native balanced partition. -/
theorem middle_center_original_cost_iff {h z : ℕ} {p : ℝ}
    (hh : 0<h) (hp : 1≤p) (hz : z≤h/2) :
    let G := completeBipartiteGraph (Fin (3*h)) (Fin (3*(2*h)-3*h))
    ((∃ t : Fin (3*h) ⊕ Fin (3*(2*h)-3*h)→Fin 3,
       balanced (2*h) t ∧ graphCost p G t=middlePair h p z) ∧
     ∀ t : Fin (3*h) ⊕ Fin (3*(2*h)-3*h)→Fin 3,
       balanced (2*h) t → middlePair h p z≤graphCost p G t) ↔
    middleThresholdCondition h p z := by
  obtain ⟨d,hd,⟨q,hq,hqc⟩,hall⟩ := native_minimum (k:=3)
    (m:=2*h) (a:=3*h) (by omega) hp (by omega)
  have H := middle_center_minimum_iff hh (by linarith : 0<p) hz
  constructor
  · rintro ⟨⟨t,ht,htc⟩,hl⟩
    have hdle := (hall t ht).trans_eq htc
    have hdge := (hl q hq).trans_eq hqc
    have he := le_antisymm hdle hdge
    exact H.mp (hd.trans (congrArg some he))
  · intro he
    have hE := Option.some.inj (hd.symm.trans (H.mpr he))
    rw [hE] at hqc hall
    exact ⟨⟨q,hq,hqc⟩,hall⟩

/-- For every real p>=5/2, the central even-shore optimum equals
the balanced pair. This does not assert the outer-shore global optimum. -/
theorem middle_center_balanced {h : ℕ} {p : ℝ} (hh : 0<h) (hp : 5/2≤p) :
    minimumValue p 3 (2*h) (3*h)=some (middlePair h p (h/2:ℕ)) :=
  (middle_center_minimum_iff hh (by linarith : 0<p) le_rfl).mpr
    ((middlePair_minimal_iff (by linarith : 0<p) (le_refl (h/2))).mp (middle_balanced_minimal hp))

#print axioms middle_center_candidates
#print axioms middle_center_minimum_iff
#print axioms middle_center_original_cost_iff
#print axioms middle_center_balanced
end
end SparsePartition.RealPower
