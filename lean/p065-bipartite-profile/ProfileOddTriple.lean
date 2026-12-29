import ProfileOddCore

open scoped BigOperators
namespace SparsePartition

lemma triple_odd_polynomial (v : ℤ) (hv : 4≤v) (s : ℕ) (hs : s<3) :
    (s:ℤ)*f (2*(3*v+s-1)+1) (v+1)+(3-s:ℕ)*f (2*(3*v+s-1)+1) v <
      oddTarget (3*v+s-1) := by
  have hcases : s=0∨s=1∨s=2 := by omega
  have hvm : 0≤v-4 := by omega
  rcases hcases with rfl|rfl|rfl
  · norm_num
    have hh : oddTarget (3*v-1)-3*f (2*(3*v-1)+1) v =
      6*(v-4)^4+72*(v-4)^3+294*(v-4)^2+420*(v-4)+56 := by unfold oddTarget f q; ring
    have hp : 0<6*(v-4)^4+72*(v-4)^3+294*(v-4)^2+420*(v-4)+56 := by positivity
    linarith only [hh,hp]
  · norm_num
    have hh : oddTarget (3*v+1-1)-(f (2*(3*v+1-1)+1) (v+1)+2*f (2*(3*v+1-1)+1) v) =
      6*(v-4)^4+80*(v-4)^3+366*(v-4)^2+612*(v-4)+180 := by unfold oddTarget f q; ring
    have hp : 0<6*(v-4)^4+80*(v-4)^3+366*(v-4)^2+612*(v-4)+180 := by positivity
    norm_num at hh
    linarith only [hh,hp]
  · norm_num
    have hh : oddTarget (3*v+2-1)-(2*f (2*(3*v+2-1)+1) (v+1)+f (2*(3*v+2-1)+1) v) =
      6*(v-4)^4+88*(v-4)^3+450*(v-4)^2+880*(v-4)+412 := by unfold oddTarget f q; ring
    have hp : 0<6*(v-4)^4+88*(v-4)^3+450*(v-4)^2+880*(v-4)+412 := by positivity
    linarith only [hh,hp]

lemma triple_odd_quota {k r u b : ℕ} (hu : 11≤u) (hr : r+3≤k) (hb : b=u ∨ b=u+1) :
    ∃ x : Fin k→ℕ, feasible (2*u+1) (r*(2*u+1)+b) x ∧ score (2*u+1) x<oddTarget u := by
  let v:=(u+1)/3
  let s:=(u+1)%3
  have hU : u+1=3*v+s := by
    have h := Nat.mod_add_div (u+1) 3
    dsimp [v,s]; omega
  have hs : s<3 := Nat.mod_lt _ (by decide)
  have hv : 4≤v := by omega
  have hp := triple_odd_polynomial (v:=(v:ℤ)) (by omega) s hs
  have hU' : (u:ℤ)=3*(v:ℤ)+(s:ℤ)-1 := by omega
  rw [←hU'] at hp
  have hmass : s*(v+1)+(3-s)*v=u+1 := by
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.add_right_comm]
    have hle := Nat.mul_le_mul_right v (show s≤3 by omega)
    omega
  rcases hb with hb|hb
  · rw [hb]
    have hcases : s=0∨s=1∨s=2 := by omega
    rcases hcases with h₀|h₁|h₂
    · rw [h₀] at hp hU
      norm_num at hp hU
      obtain ⟨x,hx,hscore⟩ := grouped_quota (k:=k) (m:=2*u+1) (a:=r*(2*u+1)+u)
        (r:=r) (l:=1) (j:=2) (u:=v-1) (v:=v) (by omega) (by omega) (by omega) (by omega)
      have hle := f_mono (m:=(2*u+1:ℤ)) (x:=(v:ℤ)-1) (y:=(v:ℤ))
        (by omega) (by omega) (by omega)
      push_cast at hscore
      rw [Int.ofNat_sub (by omega : 1≤v)] at hscore
      norm_num at hscore
      exact ⟨x,hx,by linarith only [hscore,hp,hle]⟩
    · rw [h₁] at hp hU
      norm_num at hp hU
      obtain ⟨x,hx,hscore⟩ := grouped_quota (k:=k) (m:=2*u+1) (a:=r*(2*u+1)+u)
        (r:=r) (l:=0) (j:=3) (u:=0) (v:=v) (by omega) (by omega) (by omega) (by omega)
      have hle := f_mono (m:=(2*u+1:ℤ)) (x:=(v:ℤ)) (y:=(v:ℤ)+1)
        (by omega) (by omega) (by omega)
      push_cast at hscore
      norm_num at hscore
      exact ⟨x,hx,by linarith only [hscore,hp,hle]⟩
    · rw [h₂] at hp hU
      norm_num at hp hU
      obtain ⟨x,hx,hscore⟩ := grouped_quota (k:=k) (m:=2*u+1) (a:=r*(2*u+1)+u)
        (r:=r) (l:=1) (j:=2) (u:=v+1) (v:=v) (by omega) (by omega) (by omega) (by omega)
      have hle := f_mono (m:=(2*u+1:ℤ)) (x:=(v:ℤ)) (y:=(v:ℤ)+1)
        (by omega) (by omega) (by omega)
      push_cast at hscore
      norm_num at hscore
      exact ⟨x,hx,by linarith only [hscore,hp,hle]⟩
  · rw [hb]
    obtain ⟨x,hx,hscore⟩ := grouped_quota (k:=k) (m:=2*u+1) (a:=r*(2*u+1)+(u+1))
      (r:=r) (l:=s) (j:=3-s) (u:=v+1) (v:=v) (by omega) (by omega) (by omega) (by omega)
    push_cast at hscore
    exact ⟨x,hx,by rw [hscore]; exact hp⟩

lemma odd_smaller_residual {k r u : ℕ} (hk : 3≤k) (hr : r<k) (hu : 11≤u) :
    ∃ x : Fin k→ℕ, feasible (2*u+1) (r*(2*u+1)+u) x ∧ score (2*u+1) x≤oddTarget u := by
  by_cases hspace : r+2≤k
  · obtain ⟨x,hx,hs⟩ := odd_two_witness (u:=u) (by omega) hspace
    exact ⟨x,hx,hs.le⟩
  · let a:=r*(2*u+1)+u
    have ha : a≤k*(2*u+1) := by
      have hle := Nat.mul_le_mul_right (2*u+1) (show r+1≤k by omega)
      rw [Nat.add_mul,one_mul] at hle
      dsimp [a]; omega
    have hcomp := complement_mass hr (by omega : u≤2*u+1) (rfl : a=r*(2*u+1)+u)
    have hcomp' : k*(2*u+1)-a=(k-r-1)*(2*u+1)+(u+1) := by simpa [show 2*u+1-u=u+1 by omega] using hcomp
    obtain ⟨x,hx,hs⟩ := triple_odd_quota (k:=k) (r:=k-r-1) hu (by omega) (Or.inr rfl)
    rw [←hcomp'] at hx
    have hy := complement_feasible hx
    rw [Fintype.card_fin,show k*(2*u+1)-(k*(2*u+1)-a)=a by omega] at hy
    exact ⟨complement _ x,hy,by rw [complement_score hx.1]; exact hs.le⟩

lemma odd_critical_strict {k r u b : ℕ} (hk : 4≤k) (hr : r<k) (hu : 11≤u) (hb:b=u∨b=u+1) :
    ∃ x : Fin k→ℕ, feasible (2*u+1) (r*(2*u+1)+b) x ∧ score (2*u+1) x<oddTarget u := by
  by_cases hspace : r+3≤k
  · exact triple_odd_quota hu hspace hb
  · let a:=r*(2*u+1)+b
    have hb' : b≤2*u+1 := by rcases hb with rfl|rfl <;> omega
    have ha : a≤k*(2*u+1) := by
      have hle := Nat.mul_le_mul_right (2*u+1) (show r+1≤k by omega)
      rw [Nat.add_mul,one_mul] at hle
      dsimp [a]; omega
    have hcomp := complement_mass hr hb' (rfl : a=r*(2*u+1)+b)
    have hbcomp : (2*u+1)-b=u ∨ (2*u+1)-b=u+1 := by
      rcases hb with rfl|rfl <;> omega
    obtain ⟨x,hx,hs⟩ := triple_odd_quota (k:=k) (r:=k-r-1) hu (by omega) hbcomp
    rw [←hcomp] at hx
    have hy := complement_feasible hx
    rw [Fintype.card_fin,show k*(2*u+1)-(k*(2*u+1)-a)=a by omega] at hy
    exact ⟨complement _ x,hy,by rw [complement_score hx.1]; exact hs⟩

end SparsePartition
