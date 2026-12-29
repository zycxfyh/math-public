import ProfileEven

open scoped BigOperators
namespace SparsePartition
def oddTarget (u : ℤ) : ℤ := f (2*u+1) u - 4*(u-1)

lemma odd_pair_minus (u x y : ℤ) (h : x+y=u) :
    f (2*u+1) x+f (2*u+1) y = f (2*u+1) u+2*x*y*(x*y-u-1) := by
  rw [←h]
  unfold f q
  ring
lemma odd_pair_plus (u x y : ℤ) (h : x+y=u+1) :
    f (2*u+1) x+f (2*u+1) y = f (2*u+1) u+2*x*y*(x*y+u) := by
  rw [show u=x+y-1 by omega]
  unfold f q
  ring

lemma odd_minus_lower {u x y : ℤ} (hu : 3≤u) (hx : 0≤x) (hy : 0≤y) (h : x+y=u) :
    oddTarget u ≤ f (2*u+1) x+f (2*u+1) y := by
  rw [odd_pair_minus u x y h]
  unfold oddTarget
  by_cases hx0 : x=0
  · simp [hx0]; omega
  by_cases hy0 : y=0
  · simp [hy0]; omega
  have hp : u-1≤x*y := by
    have hh := mul_nonneg (show 0≤x-1 by omega) (show 0≤y-1 by omega)
    nlinarith only [hh,h]
  have hh := mul_nonneg (show 0≤x*y-(u-1) by omega) (show 0≤x*y-2 by omega)
  have hEq : 2*x*y*(x*y-u-1)+4*(u-1)=2*(x*y-(u-1))*(x*y-2) := by ring
  nlinarith only [hh,hEq]

lemma odd_plus_lower {u x y : ℤ} (hu : 1≤u) (hx : 0≤x) (hy : 0≤y) (h : x+y=u+1) :
    oddTarget u ≤ f (2*u+1) x+f (2*u+1) y := by
  rw [odd_pair_plus u x y h]
  unfold oddTarget
  have hxy := mul_nonneg hx hy
  have hh := mul_nonneg (show 0≤2*(x*y) by omega) (show 0≤x*y+u by omega)
  linarith only [hh,hu]

lemma odd_two_witness {k r u : ℕ} (hu : 3≤u) (hr : r+2≤k) :
    ∃ x : Fin k→ℕ, feasible (2*u+1) (r*(2*u+1)+u) x ∧ score (2*u+1) x=oddTarget u := by
  obtain ⟨x,hx,hs⟩ := grouped_quota (k:=k) (m:=2*u+1) (a:=r*(2*u+1)+u)
    (r:=r) (l:=1) (j:=1) (u:=1) (v:=u-1) (by omega) (by omega) (by omega) (by omega)
  refine ⟨x,hx,?_⟩
  rw [hs]
  push_cast
  rw [Int.ofNat_sub (by omega : 1≤u)]
  unfold oddTarget f q
  ring

lemma odd_single_gap {u b : ℤ} (hu : 2≤u) (hb : 0≤b) (hb' : b≤2*u+1)
    (h₁ : b≠u) (h₂ : b≠u+1) :
    f (2*u+1) b < oddTarget u := by
  have hprod : 2≤(b-u)*(b-u-1) := by
    by_cases hh : b<u
    · have ha : 1≤u-b := by omega
      have hb : 2≤u+1-b := by omega
      have hn := mul_nonneg (show 0≤u-b-1 by omega) (show 0≤u+1-b by omega)
      nlinarith only [hn,hb]
    · have hc : u+2≤b := by omega
      have hn := mul_nonneg (show 0≤b-u-2 by omega) (show 0≤b-u-1 by omega)
      nlinarith only [hn,hc]
  have hq : q (2*u+1) b≤u*(u+1)-2 := by unfold q; nlinarith only [hprod]
  have hq0:=q_nonneg hb hb'
  have hh := mul_nonneg (show 0≤u*(u+1)-2-q (2*u+1) b by omega)
    (show 0≤u*(u+1)-2+q (2*u+1) b by omega)
  have hgap : oddTarget u - (u*(u+1)-2)^2 = 4*u^2 := by unfold oddTarget f q; ring
  have hpos : 0<4*u^2 := by positivity
  unfold f
  nlinarith only [hh,hgap,hpos]

lemma odd_low_midpoint {u b : ℕ} (hu : 11≤u) (hb : b=u ∨ b=u+1) {c : ℤ}
    (h : lowCandidate 3 (2*u+1) ((2*u+1)+b) c) : oddTarget u≤c := by
  have hb' : b<2*u+1 := by rcases hb with rfl|rfl <;> omega
  rcases h with ⟨ha,hc⟩|⟨r,z,d,e,hr,hdiv,hz,hd,he,h⟩
  · omega
  · have hdiv' : ((2*u+1)+b)/(2*u+1)=1 :=
      div_exact (by omega : 2*u+1>0) hb' (by omega : ((2*u+1)+b)=1*(2*u+1)+b)
    have hr' := hdiv.trans hdiv'
    rw [hr'] at h
    norm_num at h
    obtain ⟨he',ha,hres,hc⟩ := h
    have he0 : e=0 := by omega
    subst e
    norm_num at ha hc
    rw [hc]
    rcases hb with h|h
    · exact odd_minus_lower (by omega) (by omega) (by omega) (by omega)
    · exact odd_plus_lower (by omega) (by omega) (by omega) (by omega)

theorem odd_midpoint_minimum {u : ℕ} (hu : 11≤u) :
    minimumValue 3 (2*u+1) (3*u+1)=some (oddTarget u) := by
  have ha : 3*u+1≤3*(2*u+1) := by omega
  obtain ⟨c,hc⟩ := min_value_exists (k:=3) (m:=2*u+1) (by decide) (by omega) ha
  have hlo : oddTarget u≤c := by
    have hh := min_candidate ha hc
    rcases hh with h|h
    · have he : 3*u+1=(2*u+1)+u := by omega
      rw [he] at h
      exact odd_low_midpoint hu (Or.inl rfl) h
    · have he : 3*(2*u+1)-(3*u+1)=(2*u+1)+(u+1) := by omega
      rw [he] at h
      exact odd_low_midpoint hu (Or.inr rfl) h
  obtain ⟨x,hx,hs⟩ := odd_two_witness (k:=3) (r:=1) (u:=u) (by omega) (by decide)
  have hx' : feasible (2*u+1) (3*u+1) x := by simpa [show 3*u+1=1*(2*u+1)+u by omega] using hx
  have hhi := min_le_quota (by decide : 3>0) (by omega : 2*u+1>0) ha hc hx'
  rw [hs] at hhi
  rw [show c=oddTarget u by omega] at hc
  exact hc
end SparsePartition
