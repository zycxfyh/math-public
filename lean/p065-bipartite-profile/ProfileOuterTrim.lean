import ProfileCostOnlyMinimal
import ProfileGeneralKCross
open scoped BigOperators

namespace SparsePartition.RealPower
noncomputable section

/-- Strict shaving of an actual all-low quota vector to a smaller total. -/
lemma outer_trim_cost_strict {I : Type*} [Fintype I] {m a T : ℕ} {p : ℝ}
    {x : I→ℕ} (hp : 1≤p) (hx : feasible m a x) (hl : ∀ i, 2*x i≤m)
    (hT : T<a) :
    ∃ y : I→ℕ, feasible m T y ∧ cost m p y<cost m p x := by
  classical
  obtain ⟨y,hy,_,hs⟩ := trim (Finset.univ : Finset I) x T
    (by rw [hx.2]; exact hT.le)
  have hf : feasible m T y := ⟨fun i=>(hy i).trans (hx.1 i),hs⟩
  have hsome : ∃ i, y i<x i := by
    by_contra! h
    have he : (∑ i,y i)=(∑ i,x i) :=
      Finset.sum_congr rfl (fun i hi=>le_antisymm (hy i) (h i))
    rw [hf.2,hx.2] at he
    omega
  have hstrict (i : I) (hi : y i<x i) : F m p (y i)<F m p (x i) :=
    low_strict hp (by positivity) (by exact_mod_cast hi) (by exact_mod_cast hl i)
  have hweak (i : I) : F m p (y i)≤F m p (x i) := by
    rcases lt_or_eq_of_le (hy i) with hi|hi
    · exact (hstrict i hi).le
    · rw [hi]
  obtain ⟨j,hj⟩ := hsome
  refine ⟨y,hf,?_⟩
  unfold cost
  exact Finset.sum_lt_sum (fun i _=>hweak i) ⟨j,Finset.mem_univ j,hstrict j hj⟩

/-- Previously certified exact minimum bounds every feasible quota, also
when the proof consuming it does not choose a lexicographic minimizer. -/
lemma outer_value_lower {k m a : ℕ} {p c : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : feasible m a x)
    (hc : minimumValue p k m a=some c) : c≤cost m p x := by
  have ha : a≤k*m := by simpa using feasible_card hx
  obtain ⟨b,_,_,⟨y,hy,hyb⟩,hall⟩ := exact_minimum hm hp ha
  have hopt : costOnlyMinimal m a p y := ⟨hy,by
    intro z hz
    rw [hyb]; exact hall _ hz⟩
  have hval := (costOnly_minimum_iff hm hp hy).mp hopt
  rw [hyb] at hval
  have he := Option.some.inj (hc.symm.trans hval)
  rw [he]
  exact hall _ hx

/-- Above a terminal shore known to have its singleton value, a genuine
ordinary optimizer cannot remain in the primary all-low orientation.
This lemma needs only p≥1, not the large-p cutoff proof. -/
theorem outer_no_primary_beyond {k m a T : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hmid : m/2≤T)
    (hTa : T<a) (ham : a<m) (hterminal : minimumValue p k m T=some (F m p T))
    (hx : costOnlyMinimal m a p x) : ¬ lowForm m x := by
  classical
  intro hlo
  have hxlt (i : Fin k) : x i<m := by
    have hle : x i≤a := by
      rw [←hx.1.2]
      exact Finset.single_le_sum (fun i hi=>Nat.zero_le (x i)) (Finset.mem_univ i)
    omega
  have hxlow (i : Fin k) : 2*x i≤m := (hlo i).resolve_left (ne_of_lt (hxlt i))
  obtain ⟨y,hy,hylt⟩ := outer_trim_cost_strict hp hx.1 hxlow hTa
  have hlower := outer_value_lower hm hp hy hterminal
  have hA := single_high_anti (m:=m) (a:=T) (b:=a) hp hmid hTa.le ham.le
  have ha : a≤k*m := by simpa using feasible_card hx.1
  have hsingle := candidate_single (k:=k) hm hp ha
  rw [Nat.mod_eq_of_lt ham] at hsingle
  obtain ⟨c,_,hmin,⟨z,hz,hzc⟩,_⟩ := exact_minimum hm hp ha
  have hupper : cost m p x≤F m p a := by
    have h := hx.2 z hz
    rw [hzc] at h
    exact h.trans (hmin _ hsingle)
  linarith only [hylt,hlower,hA,hupper]

#print axioms outer_trim_cost_strict
#print axioms outer_value_lower
#print axioms outer_no_primary_beyond
end
end SparsePartition.RealPower
