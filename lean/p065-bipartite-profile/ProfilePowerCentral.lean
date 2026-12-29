import ProfilePowerPair
import ProfileCubicCentral

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

lemma low_two_power_candidate {p : ℝ} {m b : ℕ} (hm : 2≤m) (hb : 2*b≤m) :
    lowCandidate p 3 m (m+b) (twoPower p m b) := by
  let d := b/2
  let z := (b+1)/2
  have hsum : d+z=b := by dsimp [d,z]; omega
  have hr : (m+b)/m=1 := div_exact (by omega) (show b<m by omega) (by omega)
  right
  refine ⟨z,d,0,?_,?_⟩
  · unfold rowOK
    rw [hr]
    change 1<3 ∧ 2*z≤m ∧ 2*d≤m ∧ (0>0→2*(d+1)≤m) ∧
      (1=0→d=0∧(0:ℕ)=0) ∧ (1>0→0<1) ∧ m+b=1*m+z+1*d+0 ∧ z+1*d+0<m
    exact ⟨by omega,by dsimp [z]; omega,by dsimp [d]; omega,by omega,by omega,by omega,by omega,by omega⟩
  · unfold twoPower
    simp [rowCost,hr,d,z]
    ring

/-- Exact original minimum on the entire central smaller-shore interval.
    No assumed restriction to equal two quotas. -/
theorem power_central_exact {p : ℝ} {m b : ℕ} (hp : 3≤p) (hm : 2≤m) (hb : 2*b≤m) :
    minimumValue p 3 m (m+b)=some (twoPower p m b) := by
  have ha : m+b≤3*m := by omega
  have hmember : candidate p 3 m (m+b) (twoPower p m b) :=
    Or.inl (low_two_power_candidate hm hb)
  have hall (c : ℝ) (hc : candidate p 3 m (m+b) c) : twoPower p m b≤c := by
    by_cases hb0 : b=0
    · obtain ⟨x,hx,hcx⟩ := candidate_realized (show 1≤p by linarith) ha hc
      have h0 : 0≤c := by
        rw [←hcx]
        unfold cost
        exact Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
          (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hx.1 i))) _)
      simpa [twoPower,hb0,zero_cost (show 1≤p by linarith)] using h0
    rcases hc with hc|hc
    · obtain ⟨x,y,hx,hy,hs,hc⟩ := low_two_row_extract (by omega : 0<m) (show b<m by omega) hc
      rw [hc]
      exact two_power_lower hp (by omega) hb hs
    · have hmass : 3*m-(m+b)=m+(m-b) := by omega
      rw [hmass] at hc
      obtain ⟨x,y,hx,hy,hs,hc⟩ := low_two_row_extract (by omega : 0<m) (show m-b<m by omega) hc
      rw [hc]
      exact two_power_trim hp (by omega) hb (by omega) hx hy
  simp only [minimumValue,ite_eq_left ha]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmember,fun c hc=>hall c (values_iff.mp hc)⟩

lemma two_power_center_eq (p : ℝ) (m : ℕ) : twoPower p m (m/2)=threeCenterCap p m := by
  unfold twoPower threeCenterCap
  rw [show m/2/2=m/4 by omega]

theorem power_center_exact {p : ℝ} {m : ℕ} (hp : 3≤p) (hm : 2≤m) :
    minimumValue p 3 m (m+m/2)=some (threeCenterCap p m) := by
  rw [←two_power_center_eq]
  exact power_central_exact hp hm (by omega)

#print axioms power_central_exact
#print axioms power_center_exact
end
end SparsePartition.RealPower
