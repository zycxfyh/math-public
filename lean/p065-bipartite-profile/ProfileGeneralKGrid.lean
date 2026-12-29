import ProfileGeneralKSupport
import ProfileGeneralKRoundedQuota

namespace SparsePartition.RealPower
noncomputable section

/-- A true affine minorant on the integer grid up to the cutoff h.
For zero remainder only the tangent at d is needed; for the nonzero
remainder the adjacent secant attains the two actual grid scores. -/
lemma general_grid_affine {p v h : ℝ} {m d e : ℕ} (hp : 3≤p) (hm : 0<m)
    (hd : d≤m) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (hend : tangent p v h≤F 1 p h)
    (hdv : (d:ℝ)/m≤v) (hdNext : 0<e→d+1≤m ∧ ((d+1:ℕ):ℝ)/m≤v) :
    ∃ C S : ℝ, C+S*d=F m p d ∧
      (0<e→C+S*(d+1:ℕ)=F m p (d+1:ℕ)) ∧
      ∀ n:ℕ, n≤m→(n:ℝ)/m≤h→C+S*n≤F m p n := by
  let a := (d:ℝ)/m
  let b := ((d+1:ℕ):ℝ)/m
  let P := partScale p m
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hP : 0<P := partScale_pos (p:=p) hm
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hSupp (x y : ℝ) (hx : 0≤x) (hxv : x≤v) (hy : 0≤y) (hyh : y≤h) :
      tangent p x y≤F 1 p y := phase_tangent_support hp hx hxv hv hvh hh hend hy hyh
  -- Convert one normalized affine line to the actual integer-scale score.
  suffices hNorm : ∃ L : ℝ,
      (∀ n:ℕ, (n:ℝ)/m≤h → F 1 p a+((n:ℝ)/m-a)*L≤F 1 p ((n:ℝ)/m)) ∧
      (0<e→F 1 p a+(b-a)*L=F 1 p b) by
    obtain ⟨L,hL,hNext⟩ := hNorm
    let C := P*(F 1 p a-a*L)
    let S := P*L/m
    have hform (n : ℕ) : C+S*n=P*(F 1 p a+((n:ℝ)/m-a)*L) := by dsimp [C,S]; ring
    refine ⟨C,S,?_,?_,?_⟩
    · rw [hform,normalized_cost hm hd]
      change P*(F 1 p a+(a-a)*L)=P*F 1 p a
      ring
    · intro he
      rw [hform,normalized_cost hm (hdNext he).1]
      change P*(F 1 p a+(b-a)*L)=P*F 1 p b
      rw [hNext he]
    · intro n hn hnh
      rw [hform,normalized_cost hm hn]
      exact mul_le_mul_of_nonneg_left (hL n hnh) hP.le
  by_cases he : e=0
  · refine ⟨D 1 p a,?_,by intro he0; omega⟩
    intro n hn
    exact hSupp a ((n:ℝ)/m) ha0 hdv (by positivity) hn
  have hpositive : 0<e := by omega
  have hb0 : 0≤b := by dsimp [b]; positivity
  have hbv := (hdNext hpositive).2
  have hab : a<b := by
    dsimp [a,b]
    apply div_lt_div_of_pos_right _ hmR
    push_cast
    linarith
  let L := (F 1 p b-F 1 p a)/(b-a)
  have hba : 0<b-a := sub_pos.mpr hab
  have hA := hSupp a b ha0 hdv hb0 (hbv.trans hvh)
  have hB := hSupp b a hb0 hbv ha0 (hdv.trans hvh)
  have hSl : D 1 p a≤L := by
    dsimp [L]
    apply (le_div_iff₀ hba).mpr
    unfold tangent at hA
    nlinarith only [hA]
  have hSu : L≤D 1 p b := by
    dsimp [L]
    apply (div_le_iff₀ hba).mpr
    unfold tangent at hB
    nlinarith only [hB]
  have hEq : F 1 p a+(b-a)*L=F 1 p b := by
    dsimp [L]; field_simp [hba.ne'] <;> ring
  refine ⟨L,?_,fun _=>hEq⟩
  intro n hnh
  let x := (n:ℝ)/m
  have hx0 : 0≤x := by dsimp [x]; positivity
  by_cases hn : n≤d
  · have hxa : x≤a := div_le_div_of_nonneg_right (by exact_mod_cast hn) hmR.le
    have h := mul_le_mul_of_nonpos_left hSl (sub_nonpos.mpr hxa)
    have hline : F 1 p a+(x-a)*L≤tangent p a x := by unfold tangent; linarith only [h]
    exact hline.trans (hSupp a x ha0 hdv hx0 hnh)
  · have hbx : b≤x := div_le_div_of_nonneg_right (by exact_mod_cast (show d+1≤n by omega)) hmR.le
    have h := mul_le_mul_of_nonneg_left hSu (sub_nonneg.mpr hbx)
    change F 1 p a+(x-a)*L≤F 1 p x
    calc
      _ = F 1 p b+(x-b)*L := by rw [←hEq]; ring
      _ ≤ tangent p b x := by unfold tangent; linarith only [h]
      _ ≤ _ := hSupp b x hb0 hbv hx0 hnh

lemma general_cost_nonneg {m n : ℕ} {p : ℝ} (hn : n≤m) : 0≤F m p n := by
  have hg : 0≤g (m:ℝ) n := by
    unfold g
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hn))
  exact Real.rpow_nonneg hg _

lemma general_cost_low_mono {p : ℝ} {m a b : ℕ}
    (hp : 1≤p) (hab : a≤b) (hb : 2*b≤m) : F m p a≤F m p b := by
  rcases eq_or_lt_of_le hab with rfl|h
  · exact le_rfl
  exact (low_strict (m:=m) hp (by positivity) (by exact_mod_cast h) (by exact_mod_cast hb)).le

/-- Bounds and affine accounting for the *balanced* residual at shore a. -/
lemma general_balanced_affine {p v h : ℝ} {k m a q : ℕ}
    (hp : 3≤p) (hk : 0<k) (hm : 0<m) (ha : a≤k*q)
    (hq : 2*q≤m) (hqv : (q:ℝ)/m≤v)
    (hv : v≤quarter) (hvh : v≤h) (hh : h≤half) (hend : tangent p v h≤F 1 p h) :
    generalBalancedScore p m k a≤(k:ℝ)*F m p q ∧
      ∃ C S : ℝ, generalBalancedScore p m k a=(k:ℝ)*C+S*a ∧
      ∀ n:ℕ, n≤m→(n:ℝ)/m≤h→C+S*n≤F m p n := by
  let d := a/k
  let e := a%k
  have he : e<k := Nat.mod_lt _ hk
  have heq : e+k*d=a := Nat.mod_add_div a k
  have hdq : d≤q := by
    by_contra! hd
    have h := Nat.mul_lt_mul_of_pos_left hd hk
    omega
  have hdNext (h : 0<e) : d+1≤q := by
    by_contra! hb
    have hd : d=q := by omega
    rw [hd] at heq
    omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hdv : (d:ℝ)/m≤v :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hdq) hmR.le).trans hqv
  have hD : F m p d≤F m p q := general_cost_low_mono (by linarith) hdq hq
  have hE : (e:ℝ)*F m p (d+1:ℕ)≤(e:ℝ)*F m p q := by
    by_cases he0 : e=0
    · simp [he0]
    exact mul_le_mul_of_nonneg_left
      (general_cost_low_mono (by linarith) (hdNext (by omega)) hq) (by positivity)
  have hcnt : ((k-e:ℕ):ℝ)+(e:ℝ)=k := by
    rw [Nat.cast_sub he.le]; ring
  have hmass : (k-e)*d+e*(d+1)=a := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have h := Nat.mul_le_mul_right d he.le
    omega
  have hmassR : ((k-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑(d+1:ℕ))=a := by exact_mod_cast hmass
  have hU : generalBalancedScore p m k a≤(k:ℝ)*F m p q := by
    change ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)≤_
    calc
      _ ≤ ((k-e:ℕ):ℝ)*F m p q+(e:ℝ)*F m p q :=
        add_le_add (mul_le_mul_of_nonneg_left hD (by positivity)) hE
      _ = _ := by rw [←add_mul,hcnt]
  obtain ⟨C,S,hC,hCNext,hL⟩ := general_grid_affine hp hm (show d≤m by omega) hv hvh hh hend hdv
    (fun he0=>⟨by have := hdNext he0; omega,
      (div_le_div_of_nonneg_right (by exact_mod_cast hdNext he0) hmR.le).trans hqv⟩)
  refine ⟨hU,C,S,?_,hL⟩
  have heCost : (e:ℝ)*F m p (d+1:ℕ)=(e:ℝ)*(C+S*(d+1:ℕ)) := by
    by_cases he0 : e=0
    · simp [he0]
    rw [hCNext (by omega : 0<e)]
  change ((k-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (d+1:ℕ)=_
  rw [←hC,heCost]
  calc
    _ = (((k-e:ℕ):ℝ)+(e:ℝ))*C+S*(((k-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑(d+1:ℕ))) := by ring
    _ = _ := by rw [hcnt,hmassR]

/-- Exact primary-row lower bound, for the original one-exception
row multiplicities. Active large coordinates alone dominate; otherwise
sum the affine grid line and use the actual total mass. -/
theorem general_primary_row_lower {p v h : ℝ} {k m a q z d e : ℕ}
    (hp : 3≤p) (hk : 2≤k) (hm : 0<m) (ha : a≤k*q) (haM : a<m)
    (hq : 2*q≤m) (hqv : (q:ℝ)/m≤v)
    (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (hend : tangent p v h≤F 1 p h) (hlarge : (k:ℝ)*F 1 p v<F 1 p h)
    (hr : rowOK k m a z d e) :
    generalBalancedScore p m k a≤rowCost p k m a z d e := by
  obtain ⟨hcap,C,S,hB,hL⟩ := general_balanced_affine hp (by omega : 0<k) hm ha hq hqv hv hvh hh hend
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hv0 : 0≤v := (by positivity : 0≤(q:ℝ)/m).trans hqv
  have hhalf : h≤(1:ℝ)/2 := hh
  have hdiv : a/m=0 := Nat.div_eq_of_lt haM
  unfold rowOK at hr
  rw [hdiv] at hr
  simp only [Nat.sub_zero,Nat.zero_mul,zero_add] at hr
  obtain ⟨_,hz,hd,he,_,helt,hmass,_⟩ := hr
  have het : e<k-1 := helt (by omega)
  have hnZ : z≤m := by omega
  have hnD : d≤m := by omega
  have hnE : d+1≤m := by omega
  have hFZ : 0≤F m p z := general_cost_nonneg hnZ
  have hFD : 0≤F m p d := general_cost_nonneg hnD
  have hFE : 0≤F m p (d+1:ℕ) := general_cost_nonneg hnE
  have hdCast : ((d+1:ℕ):ℝ)=(d:ℝ)+1 := by simp
  have hM (n : ℕ) (hn : 2*n≤m) (hnh : h≤(n:ℝ)/m) :
      generalBalancedScore p m k a≤F m p n := by
    have hqM : q≤m := by omega
    have hnM : n≤m := by omega
    have hv' : F 1 p ((q:ℝ)/m)≤F 1 p v := by
      rcases eq_or_lt_of_le hqv with heq|hlt
      · rw [heq] <;> exact le_rfl
      exact (low_strict (m:=1) (by linarith) (by positivity) hlt
        (by unfold quarter at hv; linarith)).le
    have hn' : F 1 p h≤F 1 p ((n:ℝ)/m) := by
      rcases eq_or_lt_of_le hnh with heq|hlt
      · rw [heq] <;> exact le_rfl
      have hN : 2*((n:ℝ)/m)≤1 := by
        have hnR : (2:ℝ)*n≤m := by exact_mod_cast hn
        rw [show 2*((n:ℝ)/m)=(2*(n:ℝ))/m by ring]
        exact (div_le_iff₀ hmR).mpr (by simpa using hnR)
      exact (low_strict (m:=1) (by linarith) (hv0.trans hvh) hlt hN).le
    have hV := (mul_le_mul_of_nonneg_left hv' (show 0≤(k:ℝ) by positivity)).trans
      (hlarge.le.trans hn')
    have hsc := mul_le_mul_of_nonneg_left hV (partScale_pos (p:=p) hm).le
    apply hcap.trans
    rw [normalized_cost hm hqM,normalized_cost hm hnM]
    exact (show (k:ℝ)*(partScale p m*F 1 p ((q:ℝ)/m))≤_ by nlinarith only [hsc])
  unfold rowCost
  rw [hdiv]
  simp only [Nat.sub_zero]
  -- Multiplicity k-1-e is positive; the last coordinate is active iff e>0.
  have hW : (1:ℝ)≤((k-1-e:ℕ):ℝ) := by exact_mod_cast (show 1≤k-1-e by omega)
  have hZsum : F m p z≤F m p z+((k-1-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p ((d:ℝ)+1) := by
    rw [←hdCast]
    linarith [mul_nonneg (show 0≤((k-1-e:ℕ):ℝ) by positivity) hFD,
      mul_nonneg (show 0≤(e:ℝ) by positivity) hFE]
  have hDsum : F m p d≤F m p z+((k-1-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p ((d:ℝ)+1) := by
    rw [←hdCast]
    have h := mul_le_mul_of_nonneg_right hW hFD
    simp only [one_mul] at h
    linarith [mul_nonneg (show 0≤(e:ℝ) by positivity) hFE]
  by_cases hZh : (z:ℝ)/m≤h
  · by_cases hDh : (d:ℝ)/m≤h
    · by_cases hEh : 0<e→((d+1:ℕ):ℝ)/m≤h
      · have h1 := hL z hnZ hZh
        have h2 := mul_le_mul_of_nonneg_left (hL d hnD hDh) (show 0≤((k-1-e:ℕ):ℝ) by positivity)
        have h3 : (e:ℝ)*(C+S*(d+1:ℕ))≤(e:ℝ)*F m p (d+1:ℕ) := by
          by_cases he0 : e=0
          · simp [he0]
          exact mul_le_mul_of_nonneg_left (hL (d+1) hnE (hEh (by omega))) (by positivity)
        have hcount : (1:ℝ)+((k-1-e:ℕ):ℝ)+(e:ℝ)=k := by
          exact_mod_cast (show 1+(k-1-e)+e=k by omega)
        have hmass' : z+(k-1-e)*d+e*(d+1)=a := by
          rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
          have h := Nat.mul_le_mul_right d het.le
          omega
        have hmassR : (z:ℝ)+((k-1-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑(d+1:ℕ))=a := by exact_mod_cast hmass'
        rw [hB,←hdCast]
        calc
          _ = (C+S*z)+((k-1-e:ℕ):ℝ)*(C+S*d)+(e:ℝ)*(C+S*(d+1:ℕ)) := by
            have heq : (C+S*z)+((k-1-e:ℕ):ℝ)*(C+S*d)+(e:ℝ)*(C+S*(d+1:ℕ))=
                ((1:ℝ)+((k-1-e:ℕ):ℝ)+(e:ℝ))*C+
                  S*((z:ℝ)+((k-1-e:ℕ):ℝ)*(d:ℝ)+(e:ℝ)*(↑(d+1:ℕ))) := by ring
            rw [heq,hcount,hmassR]
          _ ≤ _ := add_le_add (add_le_add h1 h2) h3
      · push_neg at hEh
        obtain ⟨he0,heh⟩ := hEh
        have hEe : (1:ℝ)≤e := by exact_mod_cast (show 1≤e by omega)
        have hsum := mul_le_mul_of_nonneg_right hEe hFE
        simp only [one_mul] at hsum
        rw [←hdCast]
        exact (hM (d+1) (he he0) heh.le).trans
          (by linarith [mul_nonneg (show 0≤((k-1-e:ℕ):ℝ) by positivity) hFD])
    · exact (hM d hd (le_of_lt (lt_of_not_ge hDh))).trans hDsum
  · exact (hM z hz (le_of_lt (lt_of_not_ge hZh))).trans hZsum

theorem general_outer_minimum {p v h : ℝ} {k m a q : ℕ}
    (hp : 3≤p) (hk : 2≤k) (hm : 0<m) (ha : a≤k*q) (haM : a<m)
    (hq : 2*q≤m) (hqv : (q:ℝ)/m≤v)
    (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (hend : tangent p v h≤F 1 p h) (hlarge : (k:ℝ)*F 1 p v<F 1 p h) :
    minimumValue p k m a=some (generalOuterScore p k m a) := by
  exact outer_minimum_of_primary_rows (by linarith) (by omega : 0<k) haM
    (fun z d e hr=>general_primary_row_lower hp hk hm ha haM hq hqv hv hvh hh hend hlarge hr)

#print axioms general_grid_affine
#print axioms general_balanced_affine
#print axioms general_primary_row_lower
#print axioms general_outer_minimum
end
end SparsePartition.RealPower
