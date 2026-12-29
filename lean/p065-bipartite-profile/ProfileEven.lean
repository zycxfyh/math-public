import ProfileAnalyticBase

open scoped BigOperators
namespace SparsePartition

lemma even_pair_exact (u x y : ℤ) (h : x+y=u) :
    f (2*u) x+f (2*u) y=u^4+2*(x*y)^2 := by
  rw [←h]
  unfold f q
  ring

lemma low_midpoint_three {u : ℕ} (hu : u>0) {c : ℤ}
    (h : lowCandidate 3 (2*u) (3*u) c) : (u:ℤ)^4≤c := by
  rcases h with ⟨ha,hc⟩|⟨r,z,d,e,hr,hdiv,hz,hd,he,h⟩
  · omega
  · have hdiv' : (3*u)/(2*u)=1 :=
      div_exact (by omega : 2*u>0) (by omega : u<2*u) (by omega : 3*u=1*(2*u)+u)
    have hr' : r=1 := hdiv.trans hdiv'
    rw [hr'] at h
    norm_num at h
    obtain ⟨he',ha,hb,hc⟩ := h
    have he0 : e=0 := by omega
    subst e
    norm_num at ha hc
    have hpair := even_pair_exact u z d (by omega)
    push_cast at hc
    rw [hc]
    nlinarith only [hpair,sq_nonneg ((z:ℤ)*d)]

theorem midpoint_three_even {u : ℕ} (hu : u>0) :
    minimumValue 3 (2*u) (3*u)=some ((u:ℤ)^4) := by
  have ha : 3*u≤3*(2*u) := by omega
  obtain ⟨c,hc⟩ := min_value_exists (k:=3) (m:=2*u) (by decide) (by omega) ha
  have hh := min_candidate ha hc
  have hlo : (u:ℤ)^4≤c := by
    rcases hh with h|h
    · exact low_midpoint_three hu h
    · have hq : 3*(2*u)-3*u=3*u := by omega
      rw [hq] at h
      exact low_midpoint_three hu h
  have hhi := even_uniform (k:=3) (by decide) hu ha hc
  rw [show c=(u:ℤ)^4 by omega] at hc
  exact hc

theorem three_even_exact {u : ℕ} (hu : u>0) :
    maximumValue 3 (2*u)=some ((u:ℤ)^4) := by
  apply max_eq_of_uniform
  · intro a ha d hd
    exact even_uniform (k:=3) (by decide) hu ha hd
  · exact ⟨3*u,by omega,midpoint_three_even hu⟩

lemma triple_even_polynomial (v : ℤ) (hv : 1≤v) (s : ℕ) (hs : s<3) :
    (s:ℤ)*f (2*(3*v+s)) (v+1)+(3-s:ℕ)*f (2*(3*v+s)) v < (3*v+s)^4 := by
  have hcases : s=0∨s=1∨s=2 := by omega
  rcases hcases with rfl|rfl|rfl
  · norm_num
    have hh : (3*v)^4-3*f (2*(3*v)) v=6*v^4 := by unfold f q; ring
    have hp : 0<6*v^4 := by positivity
    linarith only [hh,hp]
  · norm_num
    have hh : (3*v+1)^4-(f (2*(3*v+1)) (v+1)+2*f (2*(3*v+1)) v)=6*v^4+8*v^3 := by unfold f q; ring
    have hp : 0<6*v^4+8*v^3 := by positivity
    linarith only [hh,hp]
  · norm_num
    have hh : (3*v+2)^4-(2*f (2*(3*v+2)) (v+1)+f (2*(3*v+2)) v)=
      6*(v-1)^4+40*(v-1)^3+96*(v-1)^2+96*(v-1)+32 := by unfold f q; ring
    have hvm : 0≤v-1 := by omega
    have hp : 0<6*(v-1)^4+40*(v-1)^3+96*(v-1)^2+96*(v-1)+32 := by positivity
    linarith only [hh,hp]

lemma triple_even_quota {k r u : ℕ} (hu : 3≤u) (hr : r+3≤k) :
    ∃ x : Fin k→ℕ, feasible (2*u) (r*(2*u)+u) x ∧ score (2*u) x<(u:ℤ)^4 := by
  let v:=u/3
  let s:=u%3
  have hU : u=3*v+s := by
    have h := Nat.mod_add_div u 3
    dsimp [v,s]; omega
  have hs : s<3 := Nat.mod_lt _ (by decide)
  have hv : 1≤v := by omega
  have hmass : s*(v+1)+(3-s)*v=u := by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.add_right_comm]
    have hle := Nat.mul_le_mul_right v (show s≤3 by omega)
    omega
  obtain ⟨x,hx,hscore⟩ := grouped_quota (k:=k) (m:=2*u) (a:=r*(2*u)+u)
    (r:=r) (l:=s) (j:=3-s) (u:=v+1) (v:=v)
    (by omega) (by omega) (by omega) (by omega)
  have hp := triple_even_polynomial (v:=(v:ℤ)) (by omega) s hs
  have hU' : (u:ℤ)=3*(v:ℤ)+(s:ℤ) := by omega
  push_cast at hscore
  rw [← hU'] at hp
  exact ⟨x,hx,by rw [hscore]; exact hp⟩

lemma complement_mass {k r m b a : ℕ} (hr:r<k) (hb:b≤m) (ha:a=r*m+b) :
    k*m-a=(k-r-1)*m+(m-b) := by
  have hr' : k-r-1+(r+1)=k := by omega
  have hK := congrArg (fun n:ℕ=>n*m) hr'
  rw [Nat.add_mul, Nat.add_mul, one_mul] at hK
  omega

theorem even_fourplus_strict {k u : ℕ} (hk : 4≤k) (hu : 3≤u) :
    ∃ c, maximumValue k (2*u)=some c ∧ c<(u:ℤ)^4 := by
  apply max_strict_of_uniform (by omega : k>0) (by omega : 2*u>0)
  intro a ha c hc
  let r:=a/(2*u)
  let b:=a%(2*u)
  have hb : b<2*u := Nat.mod_lt a (by omega)
  have hmass : a=r*(2*u)+b := by
    have h:=Nat.mod_add_div a (2*u)
    rw [Nat.mul_comm (2*u) (a/(2*u))] at h
    dsimp [r,b]; omega
  by_cases hmid : b=u
  · have hdiv := division_cap (by omega : 2*u>0) ha
    have hr : r<k := by
      have hh : r≤k := hdiv.1
      by_contra hn
      have hrk : r=k := by omega
      have hzero : b=0 := hdiv.2 hrk
      omega
    rw [hmid] at hmass
    by_cases hspace : r+3≤k
    · obtain ⟨x,hx,hscore⟩ := triple_even_quota hu hspace
      rw [←hmass] at hx
      exact (min_le_quota (by omega) (by omega) ha hc hx).trans_lt hscore
    · have hcomp := complement_mass hr (by omega : u≤2*u) hmass
      have hcomp' : k*(2*u)-a=(k-r-1)*(2*u)+u := by simpa [show 2*u-u=u by omega] using hcomp
      obtain ⟨x,hx,hscore⟩ := triple_even_quota (r:=k-r-1) hu (by omega : k-r-1+3≤k)
      rw [←hcomp'] at hx
      have hy := complement_feasible hx
      rw [Fintype.card_fin,show k*(2*u)-(k*(2*u)-a)=a by omega] at hy
      have hle := min_le_quota (by omega) (by omega) ha hc hy
      rw [complement_score hx.1] at hle
      exact hle.trans_lt hscore
  · obtain ⟨x,hx,hscore⟩ := pure_quota (by omega : 2*u>0) ha
    have hle := min_le_quota (by omega) (by omega) ha hc hx
    rw [hscore] at hle
    have hp := even_quota_strict (u:=(u:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by omega)
    push_cast at hle
    exact hle.trans_lt hp
end SparsePartition
