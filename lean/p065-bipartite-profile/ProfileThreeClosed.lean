import ProfileOddFinal

open scoped BigOperators
namespace SparsePartition

lemma two_outer (n : ℕ) (h:n<3) (hne:n≠1) : n=0∨n=2 := by omega

def threeClosed (m : ℕ) : ℤ :=
  let u := m/2
  if m%2=0 then (u:ℤ)^4
  else if u≤10 then f m u else oddTarget u

/-- Closed squared ell-two extremal value for balanced tripartitions of
    every finite bipartite graph on 3*m vertices. -/
theorem three_closed_value {m : ℕ} (hm:m>0) :
    maximumValue 3 m=some (threeClosed m) := by
  let u:=m/2
  have h := Nat.mod_add_div m 2
  have hmod := Nat.mod_lt m (by decide : 0<2)
  by_cases he : m%2=0
  · have heq : m=2*u := by dsimp [u]; omega
    have hu : u>0 := by omega
    have hh := three_even_exact hu
    rw [←heq] at hh
    simpa [threeClosed,he,u] using hh
  · have heq : m=2*u+1 := by dsimp [u]; omega
    have hh := three_odd_exact u
    have hq : (2*(u:ℤ)+1)=(m:ℤ) := by omega
    rw [←heq] at hh
    rw [hq] at hh
    simpa [threeClosed,he,u] using hh

lemma min_complement_symm {k m a : ℕ} {c : ℤ} (ha:a≤k*m)
    (hc : minimumValue k m a=some c) :
    minimumValue k m (k*m-a)=some c := by
  have hha : k*m-a≤k*m := by omega
  have he : (values k m a).min?=some c := by simpa [minimumValue,ha] using hc
  have hh := List.min?_eq_some_iff.mp he
  have hmem : ∀ t, t∈values k m (k*m-a) ↔ t∈values k m a := by
    intro t
    simp only [values,List.mem_append,show k*m-(k*m-a)=a by omega,or_comm]
  have he' : (values k m (k*m-a)).min?=some c := List.min?_eq_some_iff.mpr
    ⟨(hmem c).mpr hh.1,fun t ht=>hh.2 t ((hmem t).mp ht)⟩
  simpa [minimumValue,hha] using he'

/-- In even part size at least six, the complete bipartite maximizing
    shore is unique: a=3u. -/
theorem even_three_shore_iff {u a : ℕ} (hu:3≤u) (ha:a≤3*(2*u)) :
    minimumValue 3 (2*u) a=some ((u:ℤ)^4) ↔ a=3*u := by
  constructor
  · intro hc
    let r:=a/(2*u)
    let b:=a%(2*u)
    have hb : b<2*u := Nat.mod_lt a (by omega)
    have hmass : a=r*(2*u)+b := by
      have h:=Nat.mod_add_div a (2*u)
      rw [Nat.mul_comm (2*u) (a/(2*u))] at h
      dsimp [r,b]; omega
    have hmid : b=u := by
      by_contra hne
      obtain ⟨x,hx,hs⟩ := pure_quota (by omega : 2*u>0) ha
      have hle := min_le_quota (by decide : 3>0) (by omega) ha hc hx
      rw [hs] at hle
      have hp := even_quota_strict (u:=(u:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by omega)
      push_cast at hle
      exact (not_lt_of_ge hle) hp
    have hr : r<3 := by
      have hd := division_cap (by omega : 2*u>0) ha
      have hle : r≤3 := hd.1
      by_contra hne
      have he : r=3 := by omega
      have hz : b=0 := hd.2 he
      omega
    rw [hmid] at hmass
    have hr1 : r=1 := by
      by_contra hn
      have hcases := two_outer r hr hn
      rcases hcases with h₀|h₂
      · rw [h₀] at hmass
        norm_num at hmass
        obtain ⟨x,hx,hs⟩ := triple_even_quota (k:=3) (r:=0) hu (by decide)
        norm_num at hx
        have hx' : feasible (2*u) a x := by rw [hmass]; exact hx
        exact (not_lt_of_ge (min_le_quota (by decide) (by omega) ha hc hx')) hs
      · have hcomp := complement_mass hr (by omega : u≤2*u) hmass
        have hcomp' : 3*(2*u)-a=u := by rw [h₂] at hcomp; norm_num at hcomp; omega
        have hcs := min_complement_symm ha hc
        rw [hcomp'] at hcs
        obtain ⟨x,hx,hs⟩ := triple_even_quota (k:=3) (r:=0) hu (by decide)
        norm_num at hx
        exact (not_lt_of_ge (min_le_quota (by decide) (by omega) (by omega) hcs hx)) hs
    rw [hr1] at hmass
    omega
  · rintro rfl
    exact midpoint_three_even (by omega)

theorem odd_three_shore_iff {u a : ℕ} (hu:11≤u) (ha:a≤3*(2*u+1)) :
    minimumValue 3 (2*u+1) a=some (oddTarget u) ↔ a=3*u+1 ∨ a=3*u+2 := by
  constructor
  · intro hc
    let r:=a/(2*u+1)
    let b:=a%(2*u+1)
    have hb : b<2*u+1 := Nat.mod_lt a (by omega)
    have hmass : a=r*(2*u+1)+b := by
      have h:=Nat.mod_add_div a (2*u+1)
      rw [Nat.mul_comm (2*u+1) (a/(2*u+1))] at h
      dsimp [r,b]; omega
    have hcrit : b=u ∨ b=u+1 := by
      by_contra hne
      obtain ⟨x,hx,hs⟩ := pure_quota (by omega : 2*u+1>0) ha
      have hle := min_le_quota (by decide : 3>0) (by omega) ha hc hx
      rw [hs] at hle
      have hp := odd_single_gap (u:=(u:ℤ)) (b:=(b:ℤ)) (by omega) (by omega) (by omega)
        (fun he=>hne (Or.inl (by omega))) (fun he=>hne (Or.inr (by omega)))
      push_cast at hle
      exact (not_lt_of_ge hle) hp
    have hr : r<3 := by
      have hd := division_cap (by omega : 2*u+1>0) ha
      have hle : r≤3 := hd.1
      by_contra hne
      have he : r=3 := by omega
      have hz : b=0 := hd.2 he
      rcases hcrit with h|h <;> omega
    have hr1 : r=1 := by
      by_contra hn
      have hcases := two_outer r hr hn
      rcases hcases with h₀|h₂
      · rw [h₀] at hmass
        norm_num at hmass
        obtain ⟨x,hx,hs⟩ := triple_odd_quota (k:=3) (r:=0) hu (by decide) hcrit
        norm_num at hx
        have hx' : feasible (2*u+1) a x := by rw [hmass]; exact hx
        exact (not_lt_of_ge (min_le_quota (by decide) (by omega) ha hc hx')) hs
      · have hcomp := complement_mass hr hb.le hmass
        rw [h₂] at hcomp
        norm_num at hcomp
        have hbcomp : 2*u+1-b=u∨2*u+1-b=u+1 := by
          rcases hcrit with he|he <;> omega
        have hcs := min_complement_symm ha hc
        rw [hcomp] at hcs
        obtain ⟨x,hx,hs⟩ := triple_odd_quota (k:=3) (r:=0) hu (by decide) hbcomp
        norm_num at hx
        exact (not_lt_of_ge (min_le_quota (by decide) (by omega) (by omega) hcs hx)) hs
    rw [hr1] at hmass
    rcases hcrit with h|h <;> omega
  · intro hh
    rcases hh with h|h
    · rw [h]; exact odd_midpoint_minimum hu
    · rw [h]
      have h' := min_complement_symm (by omega : 3*u+1≤3*(2*u+1)) (odd_midpoint_minimum hu)
      rwa [show 3*(2*u+1)-(3*u+1)=3*u+2 by omega] at h'

end SparsePartition
