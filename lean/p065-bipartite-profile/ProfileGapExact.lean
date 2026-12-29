import ProfileMonotonic

open scoped BigOperators
namespace SparsePartition

lemma low_linear_small {k m a : ℕ} {w c : ℤ} (hk:k>0) (hm:m>0) (ha:a<m)
    (hw : ∀ x : ℕ, 2*x≤m→w*x≤f m x)
    (hc : lowCandidate k m a c) : w*a≤c := by
  rcases hc with ⟨ha',hc⟩|⟨r,z,d,e,hr,hdiv,hz,hd,he,h⟩
  · have hle : m≤k*m := by simpa using Nat.mul_le_mul_right m (show 1≤k by omega)
    omega
  · have hr0 : r=0 := hdiv.trans (Nat.div_eq_of_lt ha)
    rw [hr0] at h
    let t:=k-1
    change (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=0*m+z+t*d+e ∧ z+t*d+e<m ∧
      c=f m z+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1) at h
    obtain ⟨hzero,hpos,ha',hb,hc⟩ := h
    have het : e≤t := by
      by_cases ht:t=0
      · have hh := (hzero ht).2; omega
      · exact (hpos (by omega)).le
    have he₁ := hw z hz
    have he₂ := mul_le_mul_of_nonneg_left (hw d hd) (show (0:ℤ)≤↑(t-e:ℕ) by positivity)
    have he₃ : (e:ℤ)*(w*((d:ℤ)+1))≤(e:ℤ)*f m (↑d+1) := by
      by_cases he0:e=0
      · simp [he0]
      · have h := mul_le_mul_of_nonneg_left (hw (d+1) (he (by omega))) (show (0:ℤ)≤e by omega)
        push_cast at h
        exact h
    have ha'' : (a:ℤ)=(z:ℤ)+(t:ℤ)*d+e := by
      norm_num at ha'
      exact_mod_cast ha'
    have herr : ((t-e:ℕ):ℤ)=(t:ℤ)-e := Int.ofNat_sub het
    have hmass : w*a=w*z+((t-e:ℕ):ℤ)*(w*d)+(e:ℤ)*(w*(↑d+1)) := by
      rw [ha'',herr]
      ring
    rw [hmass,hc]
    linarith only [he₁,he₂,he₃]

lemma low_complement_single {k m a : ℕ} {c : ℤ} (hk:k>0) (hm:m>0) (ha:0<a) (ha':a<m)
    (hc : lowCandidate k m (k*m-a) c) : c=f m ↑(m-a:ℕ) := by
  have hle : m≤k*m := by simpa using Nat.mul_le_mul_right m (show 1≤k by omega)
  have hmass := complement_mass (a:=a) (r:=0) (k:=k) (m:=m) (b:=a) (by omega) ha'.le (by simp)
  norm_num at hmass
  rcases hc with ⟨hEq,hc⟩|⟨r,z,d,e,hr,hdiv,hz,hd,he,h⟩
  · omega
  · have hr' : (k*m-a)/m=k-1 := by
      apply div_exact hm (by omega : m-a<m)
      exact hmass
    have hrEq : r=k-1 := hdiv.trans hr'
    rw [hrEq,show k-(k-1)-1=0 by omega] at h
    norm_num at h
    obtain ⟨⟨hd0,he0⟩,ha'',hb,hc⟩ := h
    subst d; subst e
    norm_num at ha'' hc
    have hz' : z=m-a := by omega
    simpa [hz'] using hc

/-- Explicit low-quota linear lower certificates for the only six
    small part sizes which do not improve on the three-part extremum. -/
lemma small_parameters {m : ℕ} (hm : m=2∨m=3∨m=4∨m=5∨m=7) :
    ∃ a : ℕ, ∃ w : ℤ, a>0 ∧ a<m ∧ threeClosed m≤w*a ∧
      threeClosed m≤f m ↑(m-a:ℕ) ∧ ∀ x : ℕ, 2*x≤m→w*x≤f m x := by
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,1,by decide,by decide,by decide,by decide,?_⟩
    intro x hx
    have hh : x=0∨x=1 := by omega
    rcases hh with rfl|rfl <;> decide
  · refine ⟨2,4,by decide,by decide,by decide,by decide,?_⟩
    intro x hx
    have hh : x=0∨x=1 := by omega
    rcases hh with rfl|rfl <;> decide
  · refine ⟨2,8,by decide,by decide,by decide,by decide,?_⟩
    intro x hx
    have hh : x=0∨x=1∨x=2 := by omega
    rcases hh with rfl|rfl|rfl <;> decide
  · refine ⟨3,16,by decide,by decide,by decide,by decide,?_⟩
    intro x hx
    have hh : x=0∨x=1∨x=2 := by omega
    rcases hh with rfl|rfl|rfl <;> decide
  · refine ⟨4,36,by decide,by decide,by decide,by decide,?_⟩
    intro x hx
    have hh : x=0∨x=1∨x=2∨x=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl <;> decide

lemma score_nonneg {k m : ℕ} (x : Fin k→ℕ) : 0≤score m x := by
  unfold score
  apply Finset.sum_nonneg
  intro i _
  unfold f
  positivity

theorem small_parts_equal {k m : ℕ} (hk:3≤k) (hm:m>0) (hsmall:m≤5∨m=7) :
    maximumValue k m=some (threeClosed m) := by
  obtain ⟨c,hc,_,_⟩ := native_maximum (k:=k) (m:=m) (by omega) hm
  have hhi := maximum_antitone_parts (by decide : 3>0) hm hk (three_closed_value hm) hc
  by_cases h₁ : m=1
  · have hzero : threeClosed m=0 := by rw [h₁]; decide
    have hmem := (List.max?_eq_some_iff.mp hc).1
    obtain ⟨a,ha,hval⟩ := List.mem_filterMap.mp hmem
    have ha' : a≤k*m := by have := List.mem_range.mp ha; omega
    obtain ⟨x,hx,hs⟩ := minimum_quota_realized ha' hval
    have hlo := score_nonneg (m:=m) x
    rw [hs,←hzero] at hlo
    rw [show c=threeClosed m by omega] at hc
    exact hc
  · have hcases : m=2∨m=3∨m=4∨m=5∨m=7 := by rcases hsmall with hh|hh <;> omega
    obtain ⟨a,w,ha,ha',hW,hF,hw⟩ := small_parameters hcases
    have hle : m≤k*m := by simpa using Nat.mul_le_mul_right m (show 1≤k by omega)
    have hacap : a≤k*m := by omega
    obtain ⟨d,hd⟩ := min_value_exists (by omega : k>0) hm hacap
    have hcandidate := min_candidate hacap hd
    have hlow : threeClosed m≤d := by
      rcases hcandidate with h|h
      · exact hW.trans (low_linear_small (by omega) hm ha' hw h)
      · rw [low_complement_single (by omega) hm ha ha' h]
        exact hF
    have hmem : d∈maxValues k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
    have hlo := hlow.trans ((List.max?_eq_some_iff.mp hc).2 d hmem)
    rw [show c=threeClosed m by omega] at hc
    exact hc

theorem fourplus_gap_exact {k m : ℕ} (hk:4≤k) (hm:m>0) :
    ∃ c, maximumValue k m=some c ∧ (c<threeClosed m ↔ m=6∨8≤m) ∧
      (c=threeClosed m ↔ m≤5∨m=7) := by
  by_cases hbig : m=6∨8≤m
  · obtain ⟨c,hc,hs⟩ := fourplus_strict_all hk hbig
    refine ⟨c,hc,⟨fun _=>hbig,fun _=>hs⟩,?_⟩
    constructor
    · intro he
      omega
    · intro hh
      rcases hbig with h|h <;> rcases hh with h'|h' <;> omega
  · have hsmall : m≤5∨m=7 := by omega
    refine ⟨threeClosed m,small_parts_equal (by omega) hm hsmall,?_,?_⟩
    · simp [hbig]
    · simp [hsmall]
end SparsePartition
