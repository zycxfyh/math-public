import ProfileOuterStrictSupport
import ProfileOuterAffineEquality
open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- Equality upgrade of the previous outer affine minorant.  The actual
normalised secant or tangent is strict precisely at the necessary grid slots. -/
theorem outer_strict_grid {p v h : ℝ} {m d e : ℕ}
    (hp : 3≤p) (hm : 0<m) (hd : d≤m) (hv : v≤quarter)
    (hvh : v≤h) (hh : h≤half) (hend : tangent p v h≤F 1 p h)
    (hdv : (d:ℝ)/m≤v) (hdNext : 0<e→d+1≤m ∧ ((d+1:ℕ):ℝ)/m≤v) :
    ∃ C S : ℝ, C+S*d=F m p d ∧ (0<e→C+S*(d+1:ℕ)=F m p (d+1:ℕ)) ∧
      (∀ n : ℕ, n≤m→(n:ℝ)/m≤h→C+S*n≤F m p n) ∧
      (∀ n : ℕ, n≤m→(n:ℝ)/m≤h→
        ((0<e ∧ n≠d ∧ n≠d+1) ∨ (e=0 ∧ n<d))→C+S*n<F m p n) := by
  let A := (d:ℝ)/m
  let B := ((d+1:ℕ):ℝ)/m
  let P := partScale p m
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hP : 0<P := partScale_pos (p:=p) hm
  have hA0 : 0≤A := by dsimp [A]; positivity
  have hAB : A<B := by
    dsimp [A,B]
    apply div_lt_div_of_pos_right _ hmR
    push_cast
    linarith
  have hSide (n : ℕ) : (n:ℝ)/m≤A ∨ B≤(n:ℝ)/m := by
    by_cases hn : n≤d
    · left; exact div_le_div_of_nonneg_right (by exact_mod_cast hn) hmR.le
    · right; exact div_le_div_of_nonneg_right (by exact_mod_cast (show d+1≤n by omega)) hmR.le
  have hSideStrict (n : ℕ) (hn : n≠d) (hn' : n≠d+1) :
      (n:ℝ)/m<A ∨ B<(n:ℝ)/m := by
    by_cases hnd : n<d
    · left; exact div_lt_div_of_pos_right (by exact_mod_cast hnd) hmR
    · right; exact div_lt_div_of_pos_right (by exact_mod_cast (show d+1<n by omega)) hmR
  obtain ⟨L,hNext,hL,hStrict⟩ : ∃ L : ℝ,
      (0<e → F 1 p A+(B-A)*L=F 1 p B) ∧
      (∀ n:ℕ, (n:ℝ)/m≤h → F 1 p A+((n:ℝ)/m-A)*L≤F 1 p ((n:ℝ)/m)) ∧
      (∀ n:ℕ, (n:ℝ)/m≤h →
        ((0<e ∧ n≠d ∧ n≠d+1) ∨ (e=0 ∧ n<d)) →
        F 1 p A+((n:ℝ)/m-A)*L<F 1 p ((n:ℝ)/m)) := by
    by_cases he : e=0
    · refine ⟨D 1 p A,by omega,?_,?_⟩
      · intro n hnh
        exact phase_tangent_support hp hA0 hdv hv hvh hh hend (by positivity) hnh
      · intro n hnh hs
        have hn : n<d := (hs.resolve_left (by omega)).2
        exact outer_tangent_left_strict hp (by positivity)
          (div_lt_div_of_pos_right (by exact_mod_cast hn) hmR) (hdv.trans hv)
    · have he0 : 0<e := by omega
      obtain ⟨L,hEq,hS⟩ := outer_secant_support_strict hp hA0 hAB (hdNext he0).2 hv hvh hh hend
      refine ⟨L,fun _=>hEq,?_,?_⟩
      · intro n hnh
        exact (hS _ (by positivity) hnh (hSide n)).1
      · intro n hnh hs
        obtain ⟨_,hn,hn'⟩ := hs.resolve_right (by omega)
        exact (hS _ (by positivity) hnh (hSide n)).2 (hSideStrict n hn hn')
  let C := P*(F 1 p A-A*L)
  let S := P*L/m
  have hform (n : ℕ) : C+S*n=P*(F 1 p A+((n:ℝ)/m-A)*L) := by dsimp [C,S]; ring
  refine ⟨C,S,?_,?_,?_,?_⟩
  · rw [hform,normalized_cost hm hd]
    change P*(F 1 p A+(A-A)*L)=P*F 1 p A
    ring
  · intro he
    rw [hform,normalized_cost hm (hdNext he).1]
    change P*(F 1 p A+(B-A)*L)=P*F 1 p B
    rw [hNext he]
  · intro n hn hnh
    rw [hform,normalized_cost hm hn]
    exact mul_le_mul_of_nonneg_left (hL n hnh) hP.le
  · intro n hn hnh hs
    rw [hform,normalized_cost hm hn]
    exact mul_lt_mul_of_pos_left (hStrict n hnh hs) hP

/-- Actual direct-low ordinary equality below the cutoff. No selected
lexicographic optimiser or extra row-shape assumption is used. -/
theorem outer_primary_rounded {p v h : ℝ} {k m a q : ℕ} {x : Fin k→ℕ}
    (hp : 3≤p) (hk : 0<k) (hm : 0<m) (ha : a≤k*q)
    (hq : 2*q≤m) (hqv : (q:ℝ)/m≤v) (hv : v≤quarter)
    (hvh : v≤h) (hh : h≤half) (hend : tangent p v h≤F 1 p h)
    (hlarge : (k:ℝ)*F 1 p v<F 1 p h)
    (hx : feasible m a x) (hlo : ∀ i, 2*x i≤m)
    (hcost : cost m p x≤generalBalancedScore p m k a) :
    outerRoundedShape a x := by
  classical
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hv0 : 0≤v := (by positivity : 0≤(q:ℝ)/m).trans hqv
  have hcap := (general_balanced_affine hp hk hm ha hq hqv hv hvh hh hend).1
  have hqF : F 1 p ((q:ℝ)/m)≤F 1 p v := by
    rcases lt_or_eq_of_le hqv with hlt|he
    · exact (low_strict (m:=1) (by linarith) (by positivity) hlt
        (by unfold quarter at hv; linarith)).le
    · rw [he]
  have hBig : generalBalancedScore p m k a<partScale p m*F 1 p h := by
    apply hcap.trans_lt
    rw [normalized_cost hm (show q≤m by omega)]
    have hA := (mul_le_mul_of_nonneg_left hqF (show 0≤(k:ℝ) by positivity)).trans_lt hlarge
    have h := mul_lt_mul_of_pos_left hA (partScale_pos (p:=p) hm)
    nlinarith only [h]
  have hxH (i : Fin k) : (x i:ℝ)/m≤h := by
    by_contra! hbad
    have hxM : 2*((x i:ℝ)/m)≤1 := by
      rw [show 2*((x i:ℝ)/m)=(2*(x i:ℝ))/m by ring]
      exact (div_le_iff₀ hmR).mpr (by simpa using (show (2:ℝ)*x i≤m by exact_mod_cast hlo i))
    have hF := (low_strict (m:=1) (p:=p) (by linarith) (hv0.trans hvh) hbad hxM).le
    have H := mul_le_mul_of_nonneg_left hF (partScale_pos (p:=p) hm).le
    have hterm : F m p (x i)≤cost m p x := by
      unfold cost
      exact Finset.single_le_sum (fun j _=>general_cost_nonneg (hx.1 j)) (Finset.mem_univ i)
    rw [←normalized_cost hm (hx.1 i)] at H
    linarith only [H,hterm,hBig,hcost]
  let d:=a/k
  let e:=a%k
  have he : e<k := Nat.mod_lt _ hk
  have heq : e+k*d=a := Nat.mod_add_div a k
  have hdq : d≤q := by
    by_contra! h
    have H := Nat.mul_lt_mul_of_pos_left h hk
    omega
  have hdNext (h : 0<e) : d+1≤q := by
    by_contra! hbad
    have hd : d=q := by omega
    rw [hd] at heq
    omega
  have hdv : (d:ℝ)/m≤v :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hdq) hmR.le).trans hqv
  obtain ⟨C,S,hC,hNext,hL,hStrict⟩ := outer_strict_grid hp hm (show d≤m by omega)
    hv hvh hh hend hdv (fun he=>⟨by have := hdNext he; omega,
      (div_le_div_of_nonneg_right (by exact_mod_cast hdNext he) hmR.le).trans hqv⟩)
  have hcnt : ((k-e:ℕ):ℝ)+(e:ℝ)=k := by rw [Nat.cast_sub he.le]; ring
  have hmass : (k-e)*d+e*(d+1)=a := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have H := Nat.mul_le_mul_right d he.le
    omega
  have hmassR : ((k-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑(d+1:ℕ))=a := by exact_mod_cast hmass
  have hE : (e:ℝ)*F m p (d+1:ℕ)=(e:ℝ)*(C+S*(d+1:ℕ)) := by
    by_cases he0 : e=0
    · simp [he0]
    rw [hNext (by omega : 0<e)]
  have hB : generalBalancedScore p m k a=(k:ℝ)*C+S*a := by
    change ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)=_
    rw [←hC,hE]
    calc
      _ = (((k-e:ℕ):ℝ)+(e:ℝ))*C+S*(((k-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑(d+1:ℕ))) := by ring
      _ = _ := by rw [hcnt,hmassR]
  exact outer_rounded_of_affine hk hx hB hcost
    (fun i=>hL (x i) (hx.1 i) (hxH i))
    (fun i=>hStrict (x i) (hx.1 i) (hxH i))

#print axioms outer_strict_grid
#print axioms outer_primary_rounded
end
end SparsePartition.RealPower
