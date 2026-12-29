import AuditWeightFinal
namespace MatchingCount.DenseMode

def A (m k r : Nat) : Nat := Nat.choose m r * Nat.choose (m-r) (k-2*r) * 2^(k-2*r)
def param (r s z : Nat) : Nat := Nat.choose (r+s+z) r * Nat.choose (s+z) s * 2^s
def den (r s z : Nat) : Nat := r.factorial*s.factorial*z.factorial

theorem param_factorial (r s z : Nat) :
    param r s z*den r s z=(r+s+z).factorial*2^s := by
  have H1:=Nat.choose_mul_factorial_mul_factorial (show r≤r+s+z by omega)
  have H2:=Nat.choose_mul_factorial_mul_factorial (show s≤s+z by omega)
  rw [show r+s+z-r=s+z by omega] at H1
  rw [show s+z-s=z by omega] at H2
  unfold param den
  calc
    _ = (Nat.choose (r+s+z) r*r.factorial)*
        (Nat.choose (s+z) s*s.factorial*z.factorial)*2^s := by ring
    _ = _ := by rw [H2,H1]

theorem param_step (r s z : Nat) :
    4*(r+1)*(z+1)*param (r+1) s (z+1) =
      (s+2)*(s+1)*param r (s+2) z := by
  let D:=den r s z
  have hD:0<D:=by dsimp [D,den];positivity
  have h1:den (r+1) s (z+1)=(r+1)*(z+1)*D:=by
    dsimp [D,den]
    rw [Nat.factorial_succ r,Nat.factorial_succ z]
    ring
  have h2:den r (s+2) z=(s+2)*(s+1)*D:=by
    dsimp [D,den]
    rw [Nat.factorial_succ (s+1),Nat.factorial_succ s]
    ring
  apply Nat.eq_of_mul_eq_mul_right hD
  calc
    _ = 4*(param (r+1) s (z+1)*den (r+1) s (z+1)) := by rw [h1];ring
    _ = 4*((r+1+s+(z+1)).factorial*2^s) := by rw [param_factorial]
    _ = (r+(s+2)+z).factorial*2^(s+2) := by
      rw [show r+1+s+(z+1)=r+(s+2)+z by omega,pow_add]
      ring
    _ = param r (s+2) z*den r (s+2) z := (param_factorial _ _ _).symm
    _ = _ := by rw [h2];ring

theorem A_param (m k r : Nat) (hk:k≤m) (hr:2*r≤k) :
    A m k r = param r (k-2*r) (m-k+r) := by
  unfold A param
  rw [show r+(k-2*r)+(m-k+r)=m by omega,
    show k-2*r+(m-k+r)=m-r by omega]

theorem A_step (m k r : Nat) (hk:k≤m) (hr:2*(r+1)≤k) :
    4*(r+1)*(m-k+r+1)*A m k (r+1) = (k-2*r)*(k-2*r-1)*A m k r := by
  let s:=k-2*(r+1)
  let z:=m-k+r
  have H:=param_step r s z
  rw [A_param m k (r+1) hk hr,A_param m k r hk (by omega)]
  have hs:k-2*r=s+2:=by dsimp [s];omega
  have hs':k-2*r-1=s+1:=by dsimp [s];omega
  have hz:m-k+(r+1)=z+1:=by dsimp [z];omega
  change 4*(r+1)*(z+1)*param (r+1) s (m-k+(r+1)) =
    (k-2*r)*(k-2*r-1)*param r (k-2*r) z
  rw [hs',hs,hz]
  exact H

theorem A_pos (m k r : Nat) (hk:k≤m) (hr:2*r≤k) : 0<A m k r := by
  unfold A
  exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))) (by positivity)

def numerator (k : Nat) : Nat := (k+1)*(k+2)
def divisor (m : Nat) : Nat := 4*m+6
def mode (m k : Nat) : Nat := numerator k/divisor m

theorem coefficient_identity (m k r : Nat) (hk:k≤m) (hr:2*(r+1)≤k) :
    (k-2*r)*(k-2*r-1)+divisor m*(r+1) =
      4*(r+1)*(m-k+r+1)+numerator k := by
  let s:=k-2*(r+1)
  let z:=m-k+r
  have hs:k-2*r=s+2:=by dsimp [s];omega
  have hs':k-2*r-1=s+1:=by dsimp [s];omega
  have hm:m=r+s+z+2:=by dsimp [s,z];omega
  have hK:k=2*r+s+2:=by dsimp [s];omega
  change (k-2*r)*(k-2*r-1)+(4*m+6)*(r+1) =
    4*(r+1)*(z+1)+(k+1)*(k+2)
  rw [hs',hs,hm,hK]
  ring

theorem mode_feasible (m k : Nat) (h1:0<k) (hk:k≤m) : 2*mode m k≤k := by
  by_cases h:k=1
  · subst k
    have hd:6<4*m+6:=by omega
    have H:6/(4*m+6)=0:=Nat.div_eq_of_lt hd
    change 2*(6/(4*m+6))≤1
    simp [H]
  · have hk2:2≤k:=by omega
    have H:2*numerator k≤k*divisor m:=by
      unfold numerator divisor
      have h1:k*k≤k*m:=Nat.mul_le_mul_left _ hk
      have h2:2≤k*k:=by nlinarith
      nlinarith
    have H2:=Nat.div_mul_le_self (numerator k) (divisor m)
    have H3:2*mode m k*divisor m≤k*divisor m:=by
      calc
        _ = 2*(mode m k*divisor m) := by ring
        _ ≤ 2*numerator k := Nat.mul_le_mul_left _ H2
        _ ≤ _ := H
    exact Nat.le_of_mul_le_mul_right H3 (by unfold divisor;omega)

theorem step_up (m k r : Nat) (hk:k≤m) (hr:2*(r+1)≤k) (hle:r<mode m k) :
    A m k r≤A m k (r+1) := by
  have H:=Nat.div_mul_le_self (numerator k) (divisor m)
  have H1:divisor m*(r+1)≤numerator k:=by
    calc
      _ ≤ divisor m*mode m k := Nat.mul_le_mul_left _ (by omega)
      _ = mode m k*divisor m := by ring
      _ ≤ _ := H
  have H2:=coefficient_identity m k r hk hr
  have hc:4*(r+1)*(m-k+r+1)≤(k-2*r)*(k-2*r-1):=by omega
  have H3:=A_step m k r hk hr
  have H4:=Nat.mul_le_mul_right (A m k r) hc
  rw [← H3] at H4
  exact Nat.le_of_mul_le_mul_left H4 (by positivity)

theorem step_down (m k r : Nat) (hk:k≤m) (hr:2*(r+1)≤k) (hle:mode m k≤r) :
    A m k (r+1)<A m k r := by
  have h0:0<divisor m:=by unfold divisor;omega
  have H1:numerator k<(r+1)*divisor m:=Nat.lt_mul_of_div_lt (by change mode m k<r+1;omega) h0
  have H1':numerator k<divisor m*(r+1):=by simpa [Nat.mul_comm] using H1
  have H2:=coefficient_identity m k r hk hr
  have hc:(k-2*r)*(k-2*r-1)<4*(r+1)*(m-k+r+1):=by omega
  have H3:=A_step m k r hk hr
  have H4:=Nat.mul_lt_mul_of_pos_right hc (A_pos m k r hk (by omega))
  rw [← H3] at H4
  exact Nat.lt_of_mul_lt_mul_left H4

theorem rising (m k a b : Nat) (hk:k≤m) (h1:0<k) (hab:a≤b) (hb:b≤mode m k) :
    A m k a≤A m k b := by
  induction b with
  | zero =>
    have H:a=0:=by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases h:a=b+1
    · subst a;exact le_rfl
    · have H:=mode_feasible m k h1 hk
      exact (ih (by omega) (by omega)).trans (step_up m k b hk (by omega) (by omega))

theorem descending_mode (m k r : Nat) (hk:k≤m) (h1:0<k)
    (hr:2*r≤k) (hgt:mode m k<r) : A m k r<A m k (mode m k) := by
  induction r with
  | zero => omega
  | succ r ih =>
    have H1:mode m k≤r:=by omega
    have hs:=step_down m k r hk hr H1
    by_cases he:r=mode m k
    · simpa [he] using hs
    · exact hs.trans (ih (by omega) (by omega))

theorem mode_largest (m k : Nat) (h1:0<k) (hk:k≤m) :
    2*mode m k≤k ∧
      (∀ r,2*r≤k→A m k r≤A m k (mode m k)) ∧
      (∀ r,2*r≤k→mode m k<r→A m k r<A m k (mode m k)) := by
  refine ⟨mode_feasible m k h1 hk,?_,?_⟩
  · intro r hr
    by_cases h:r≤mode m k
    · exact rising m k r _ hk h1 h (le_rfl)
    · exact le_of_lt (descending_mode m k r hk h1 hr (by omega))
  · intro r hr hgt
    exact descending_mode m k r hk h1 hr hgt

theorem mode_median (m : Nat) (hm:0<m) : mode m m=(m+1)/4 := by
  let r:=(m+1)/4
  have H1:4*r≤m+1:=by
    have H:=Nat.div_mul_le_self (m+1) 4
    simpa [r,Nat.mul_comm] using H
  have H2:m+2≤4*(r+1):=by dsimp [r];omega
  have HR:2*r≤m+1:=by omega
  change (m+1)*(m+2)/(4*m+6)=r
  apply Nat.div_eq_of_lt_le
  · have L:=Nat.mul_le_mul_right (m+1) H1
    calc
      _ = (4*r)*(m+1)+2*r := by ring
      _ ≤ (m+1)*(m+1)+(m+1) := Nat.add_le_add L HR
      _ = _ := by ring
  · have H:=Nat.mul_le_mul_right (m+1) H2
    calc
      _ = (m+2)*(m+1) := by ring
      _ ≤ (4*(r+1))*(m+1) := H
      _ < (4*(r+1))*(m+1)+2*(r+1) := by omega
      _ = _ := by ring

theorem step_strict_up (m k r : Nat) (hk:k≤m) (hr:2*(r+1)≤k)
    (hstrict:divisor m*(r+1)<numerator k) : A m k r<A m k (r+1) := by
  have H2:=coefficient_identity m k r hk hr
  have hc:4*(r+1)*(m-k+r+1)<(k-2*r)*(k-2*r-1):=by omega
  have H3:=A_step m k r hk hr
  have H4:=Nat.mul_lt_mul_of_pos_right hc (A_pos m k r hk (by omega))
  rw [← H3] at H4
  exact Nat.lt_of_mul_lt_mul_left H4

theorem step_equal (m k r : Nat) (hk:k≤m) (hr:2*(r+1)≤k)
    (he:divisor m*(r+1)=numerator k) : A m k r=A m k (r+1) := by
  have H2:=coefficient_identity m k r hk hr
  have hc:4*(r+1)*(m-k+r+1)=(k-2*r)*(k-2*r-1):=by omega
  have H3:=A_step m k r hk hr
  rw [← hc] at H3
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) H3).symm

theorem mode_tie_exact (m k r : Nat) (hk:k≤m) (h1:0<k) (hr:2*r≤k) :
    A m k r=A m k (mode m k) ↔
      r=mode m k ∨ (r+1=mode m k ∧ numerator k % divisor m=0) := by
  have hm:=mode_feasible m k h1 hk
  have hdiv:0<divisor m:=by unfold divisor;omega
  have hF:=Nat.mod_add_div (numerator k) (divisor m)
  change numerator k % divisor m + divisor m*mode m k=numerator k at hF
  constructor
  · intro he
    by_cases h:r=mode m k
    · exact Or.inl h
    · have hlt:r<mode m k:=by
        by_contra hn
        have H:=descending_mode m k r hk h1 hr (by omega)
        omega
      have hr':2*(r+1)≤k:=by omega
      by_cases ht:r+1=mode m k ∧ numerator k % divisor m=0
      · exact Or.inr ht
      · have hstrict:divisor m*(r+1)<numerator k:=by
          by_cases hes:r+1=mode m k
          · have hn:numerator k % divisor m≠0:=fun h=>ht ⟨hes,h⟩
            rw [hes]
            omega
          · have hlt':r+1<mode m k:=by omega
            have H:=Nat.mul_lt_mul_of_pos_left hlt' hdiv
            omega
        have H1:=step_strict_up m k r hk hr' hstrict
        have H2:=rising m k (r+1) (mode m k) hk h1 (by omega) (le_rfl)
        exact False.elim ((ne_of_lt (H1.trans_le H2)) he)
  · rintro (h|⟨h,hz⟩)
    · simp [h]
    · have H:divisor m*(r+1)=numerator k:=by rw [h];omega
      rw [← h]
      exact step_equal m k r hk (by omega) H

#print axioms param_step
#print axioms A_step
#print axioms mode_largest
#print axioms mode_tie_exact
end MatchingCount.DenseMode

