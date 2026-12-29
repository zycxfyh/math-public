import ProfileOddTriple

open scoped BigOperators
namespace SparsePartition

lemma odd_uniform {k u a : ℕ} (hk:3≤k) (hu:11≤u) (ha:a≤k*(2*u+1))
    {c : ℤ} (hc : minimumValue k (2*u+1) a=some c) : c≤oddTarget u := by
  let r:=a/(2*u+1)
  let b:=a%(2*u+1)
  have hb : b<2*u+1 := Nat.mod_lt a (by omega)
  have hmass : a=r*(2*u+1)+b := by
    have h:=Nat.mod_add_div a (2*u+1)
    rw [Nat.mul_comm (2*u+1) (a/(2*u+1))] at h
    dsimp [r,b]; omega
  have hr_if : 0<b → r<k := by
    intro hpos
    have hdiv := division_cap (by omega : 2*u+1>0) ha
    have hle : r≤k := hdiv.1
    by_contra hn
    have heq : r=k := by omega
    have hz : b=0 := hdiv.2 heq
    omega
  by_cases h₀ : b=u
  · have hr := hr_if (by omega)
    obtain ⟨x,hx,hs⟩ := odd_smaller_residual (r:=r) hk hr hu
    rw [h₀] at hmass
    rw [←hmass] at hx
    exact (min_le_quota (by omega) (by omega) ha hc hx).trans hs
  by_cases h₁ : b=u+1
  · have hr := hr_if (by omega)
    have hcomp := complement_mass hr hb.le hmass
    rw [h₁,show 2*u+1-(u+1)=u by omega] at hcomp
    have hrl : k-r-1<k := by
      rw [Nat.sub_sub]
      exact Nat.sub_lt (lt_of_lt_of_le (by decide : 0<3) hk) (Nat.succ_pos r)
    obtain ⟨x,hx,hs⟩ := odd_smaller_residual (k:=k) (r:=k-r-1) (u:=u) hk hrl hu
    rw [←hcomp] at hx
    have hy := complement_feasible hx
    rw [Fintype.card_fin,show k*(2*u+1)-(k*(2*u+1)-a)=a by omega] at hy
    have hle := min_le_quota (by omega) (by omega) ha hc hy
    rw [complement_score hx.1] at hle
    exact hle.trans hs
  · obtain ⟨x,hx,hscore⟩ := pure_quota (by omega : 2*u+1>0) ha
    have hle := min_le_quota (by omega) (by omega) ha hc hx
    rw [hscore] at hle
    have hp := odd_single_gap (u:=(u:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by omega) (by omega) (by omega)
    push_cast at hle
    exact hle.trans hp.le

theorem three_odd_large {u : ℕ} (hu:11≤u) :
    maximumValue 3 (2*u+1)=some (oddTarget u) := by
  apply max_eq_of_uniform
  · intro a ha d hd
    exact odd_uniform (by decide : 3≤3) hu ha hd
  · exact ⟨3*u+1,by omega,odd_midpoint_minimum hu⟩

theorem odd_fourplus_strict {k u : ℕ} (hk : 4≤k) (hu:11≤u) :
    ∃ c, maximumValue k (2*u+1)=some c ∧ c<oddTarget u := by
  apply max_strict_of_uniform (by omega : k>0) (by omega : 2*u+1>0)
  intro a ha c hc
  let r:=a/(2*u+1)
  let b:=a%(2*u+1)
  have hb : b<2*u+1 := Nat.mod_lt a (by omega)
  have hmass : a=r*(2*u+1)+b := by
    have h:=Nat.mod_add_div a (2*u+1)
    rw [Nat.mul_comm (2*u+1) (a/(2*u+1))] at h
    dsimp [r,b]; omega
  by_cases hcrit : b=u ∨ b=u+1
  · have hpos : 0<b := by rcases hcrit with h|h <;> omega
    have hdiv := division_cap (by omega : 2*u+1>0) ha
    have hr : r<k := by
      have hle : r≤k := hdiv.1
      by_contra hn
      have heq : r=k := by omega
      have hz : b=0 := hdiv.2 heq
      omega
    obtain ⟨x,hx,hs⟩ := odd_critical_strict hk hr hu hcrit
    rw [←hmass] at hx
    exact (min_le_quota (by omega) (by omega) ha hc hx).trans_lt hs
  · obtain ⟨x,hx,hscore⟩ := pure_quota (by omega : 2*u+1>0) ha
    have hle := min_le_quota (by omega) (by omega) ha hc hx
    rw [hscore] at hle
    have hp := odd_single_gap (u:=(u:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by omega)
      (fun he => hcrit (Or.inl (by omega))) (fun he => hcrit (Or.inr (by omega)))
    push_cast at hle
    exact hle.trans_lt hp

-- The finitely many exceptional odd part sizes, proved by ordinary kernel
-- evaluation of the previously proved exact executable profile.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem three_odd_small {u : ℕ} (hu:u≤10) :
    maximumValue 3 (2*u+1)=some (f (2*u+1) u) := by
  have hh : u=0∨u=1∨u=2∨u=3∨u=4∨u=5∨u=6∨u=7∨u=8∨u=9∨u=10 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem three_odd_exact (u : ℕ) :
    maximumValue 3 (2*u+1)=some (if u≤10 then f (2*u+1) u else oddTarget u) := by
  by_cases hu : u≤10
  · simpa [hu] using three_odd_small hu
  · simpa [hu] using three_odd_large (by omega : 11≤u)

end SparsePartition
