import ProfileGeneralKArgmaxGeometry

namespace SparsePartition.RealPower
noncomputable section

/-- A native refinement of the verified explicit size gates: all maximizing
smaller shores are exactly the tied or untied two adjacent crossing shores.
The strict middle gap and floor location are explicit. -/
theorem generalK_argmax_large_components {p v h : ℝ} {k m : ℕ}
    (hp:3≤p) (hk:4≤k) (hm:2≤m)
    (huv:generalUnit k p<v) (hv:v<1/((k:ℝ)+1)) (hvh:1/((k:ℝ)+1)<h) (hh:h<half)
    (ht:tangent p v h≤F 1 p h) (hlarge:(k:ℝ)*F 1 p v<F 1 p h)
    (hs:1≤(v-generalUnit k p)*(m:ℝ))
    (hgap:(2*(k:ℝ)-1)*p/m<generalKLimit p k-generalMiddleCap p k)
    (hsize:(k:ℝ)≤((k:ℝ)*generalUnit k p-half)*(m:ℝ)) :
    ∃ q j, k*q<m ∧ m/2≤j ∧ j≤k*q ∧
      generalBalancedScore p m k j≤F m p j ∧
      (j<k*q → F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) ∧
      (∀ b,m/2≤b → b≤k*q → generalBalancedScore p m k b≤F m p b → b≤j) ∧
      maximumValue p k m=some (generalOuterMaximum p k m q j) ∧
      (∀ a≤k*m, let b := min a (k*m-a)
        minimumValue p k m a=some (generalOuterMaximum p k m q j) ↔
        (b=j ∨ b=generalCut k q j) ∧
          generalOuterScore p k m b=generalOuterMaximum p k m q j) ∧
      (∀ a≤k*m, minimumValue p k m a=some (generalOuterMaximum p k m q j) →
        let b := min a (k*m-a)
        k*⌊generalUnit k p*(m:ℝ)⌋₊≤b ∧
        (k:ℝ)*generalUnit k p*(m:ℝ)-(k:ℝ)<(b:ℝ) ∧
        (b:ℝ)≤(k:ℝ)*generalUnit k p*(m:ℝ)+1) := by
  have hm0 : 0<m := by omega
  have hk0 : 0<k := by omega
  have hkR : (4:ℝ)≤k := by exact_mod_cast hk
  have hkR0 : 0<(k:ℝ) := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hvq : v≤quarter := hv.le.trans
    ((div_le_iff₀ (show 0<(k:ℝ)+1 by linarith)).mpr (by unfold quarter; linarith))
  obtain ⟨q,hT,hq,hqu,hqv,hmid,hend⟩ := general_cutoff_gates hp hk hm0 huv hv hs
  have hqQuarter : (q:ℝ)/m≤quarter := hqv.trans hvq
  obtain ⟨hu0,huCap,hsig,h0cap,hbalance⟩ := generalK_crossing_geometry hkR hp
  have hTstrictR : (m:ℝ)<2*(k:ℝ)*(q:ℝ) := by
    have H := (le_div_iff₀ hmR).mp hqu
    have H₁ := mul_le_mul_of_nonneg_left H hkR0.le
    have H₂ := mul_lt_mul_of_pos_right hsig hmR
    unfold half at H₂
    nlinarith only [H₁,H₂]
  have hTstrict : m<2*(k*q) := by
    rw [←Nat.mul_assoc]
    exact_mod_cast hTstrictR
  obtain ⟨j₀,hj₀,hj₀T,hj₀B,_⟩ := general_cross_exists hp (show 2≤k by omega) hm0 hT hq hqv hvq
    (hv.le.trans hvh.le) hh.le ht hlarge hmid
  obtain ⟨j,hj0,hj,hB,hN,hlast⟩ := general_argmax_last_cross ⟨j₀,hj₀,hj₀T,hj₀B⟩
  let O := generalOuterMaximum p k m q j
  have hP := partScale_pos (p:=p) hm0
  obtain ⟨a,ha,hW⟩ := general_outer_floor_witness hp hk hm0 hT hq hqu
  have hcov := general_cross_controls hp hk0 hT hq hj0 hj hB hN ha
  have hOL : partScale p m*(generalKLimit p k-(k:ℝ)*p/m)≤O := hW.trans hcov
  have hMiddle : partScale p m*(generalMiddleCap p k+((k:ℝ)-1)*p/m)<O := by
    apply (mul_lt_mul_of_pos_left _ hP).trans_le hOL
    change generalMiddleCap p k+((k:ℝ)-1)*p/m<generalKLimit p k-(k:ℝ)*p/m
    simp only [div_eq_mul_inv] at hgap ⊢
    nlinarith only [hgap]
  have hExact := general_cross_exact hp hk hm0 hT hq hqv hvq (hv.le.trans hvh.le) hh.le
    ht hlarge hj0 hj hB hN hend hMiddle.le
  have houter (a : ℕ) (ha : a≤k*q) : minimumValue p k m a=some (generalOuterScore p k m a) :=
    general_outer_minimum hp (by omega) hm0 ha (by omega) hq hqv hvq (hv.le.trans hvh.le) hh.le ht hlarge
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m (show 1≤k by omega)
  have hiff := general_argmax_of_strict_bounds (p:=p) (C:=O) hT hj0 hj hB hN hend rfl
    (general_balanced_strict_of_step hp hk0 hq (fun a _=>general_argmax_increment hk0))
    (fun a b ha hab hb=>general_argmax_high_strict (by linarith : 1≤p) (by omega) hab hb.le)
    (fun a ha hb=>general_argmax_high_strict (by linarith : 1≤p) hTstrict ha hb.le)
    houter
    (general_cross_controls hp hk0 hT hq hj0 hj hB hN le_rfl)
    (fun a ha hb=>general_argmax_single_bound (by linarith : 1≤p) hm0 (by omega) hb)
    (fun a ha hb=>by
      obtain ⟨c,hc,hbound⟩ := general_middle_upper hp hk hm0 ha hb
      exact ⟨c,hc,hbound.trans_lt hMiddle⟩)
  have hfull (a:ℕ) (ha:a≤k*m) :
      let b:= min a (k*m-a)
      minimumValue p k m a=some O ↔
        (b=j ∨ b=generalCut k q j) ∧ generalOuterScore p k m b=O := by
    let b:=min a (k*m-a)
    have hb : 2*b≤k*m := by dsimp [b]; omega
    change minimumValue p k m a=some O ↔ (b=j ∨ b=generalCut k q j) ∧ generalOuterScore p k m b=O
    have he : (minimumValue p k m a=some O) ↔ (minimumValue p k m b=some O) := by
      by_cases h : a≤k*m-a
      · simp [b,min_eq_left h]
      · rw [show b=k*m-a by exact min_eq_right (by omega)]
        exact general_argmax_flip ha
    exact he.trans (hiff b hb)
  obtain ⟨d,hd,hd',hd0,hdT,hfloor⟩ := general_argmax_floor_data hp hk hm hT hqu hsize
  have hFloor : ⌊generalUnit k p*(m:ℝ)⌋₊=d :=
    (Nat.floor_eq_iff (mul_nonneg hu0.le hmR.le)).mpr ⟨hd,hd'⟩
  have hJU := general_argmax_jupper hp hk hm hj0 hj hT hq hqQuarter hB
  have hloc := general_argmax_location hk0 hd hd' hd0 hdT hfloor hlast hJU
  refine ⟨q,j,hT,hj0,hj,hB,hN,hlast,hExact,hfull,?_⟩
  intro a ha hmax
  have hmemb := (hfull a ha).mp hmax
  rw [hFloor]
  exact hloc _ hmemb.1

/-- Fixed integer k≥4 and fixed real p≥3: all maximizing complete-bipartite
shore orders eventually classified and localized, not just one witness. -/
theorem generalK_argmax_eventual {k : ℕ} {p : ℝ} (hk:4≤k) (hp:3≤p) :
    ∃ N:ℕ, 0<N ∧ ∀ m≥N, ∃ q j, k*q<m ∧ m/2≤j ∧ j≤k*q ∧
      generalBalancedScore p m k j≤F m p j ∧
      (j<k*q → F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) ∧
      (∀ b,m/2≤b → b≤k*q → generalBalancedScore p m k b≤F m p b → b≤j) ∧
      maximumValue p k m=some (generalOuterMaximum p k m q j) ∧
      (∀ a≤k*m, let b := min a (k*m-a)
        minimumValue p k m a=some (generalOuterMaximum p k m q j) ↔
        (b=j ∨ b=generalCut k q j) ∧
          generalOuterScore p k m b=generalOuterMaximum p k m q j) ∧
      (∀ a≤k*m, minimumValue p k m a=some (generalOuterMaximum p k m q j) →
        let b := min a (k*m-a)
        k*⌊generalUnit k p*(m:ℝ)⌋₊≤b ∧
        (k:ℝ)*generalUnit k p*(m:ℝ)-(k:ℝ)<(b:ℝ) ∧
        (b:ℝ)≤(k:ℝ)*generalUnit k p*(m:ℝ)+1) := by
  have hkR : (4:ℝ)≤k := by exact_mod_cast hk
  obtain ⟨v,h,huv,hv,hvh,hh,ht,hlarge⟩ := generalK_cutoff_exists hkR hp
  obtain ⟨_,_,hsig,_,_⟩ := generalK_crossing_geometry hkR hp
  let L := v-generalUnit k p
  let D := generalKLimit p k-generalMiddleCap p k
  let S := (k:ℝ)*generalUnit k p-half
  have hL : 0<L := sub_pos.mpr huv
  have hD : 0<D := sub_pos.mpr (generalK_strict_middle_cap hk hp).2
  have hS : 0<S := sub_pos.mpr hsig
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2:ℝ) (max (1/L) (max ((2*(k:ℝ)-1)*p/D) ((k:ℝ)/S))))
  have hNpos : 0<N := by
    have h2 : (2:ℝ)<N := (le_max_left _ _).trans_lt hN
    exact_mod_cast (show (0:ℝ)<N by linarith)
  refine ⟨N,hNpos,?_⟩
  intro m hm
  have hmR : (N:ℝ)≤m := by exact_mod_cast hm
  have hm2R : (2:ℝ)<m := (le_max_left _ _).trans_lt (hN.trans_le hmR)
  have hm2 : 2≤m := by exact_mod_cast hm2R.le
  have hmPos : 0<(m:ℝ) := by linarith
  have h1 : 1/L<(m:ℝ) :=
    ((le_max_left _ _).trans (le_max_right 2 _)).trans_lt (hN.trans_le hmR)
  have h2 : (2*(k:ℝ)-1)*p/D<(m:ℝ) :=
    ((le_max_left _ _).trans ((le_max_right (1/L) _).trans (le_max_right 2 _))).trans_lt (hN.trans_le hmR)
  have h3 : (k:ℝ)/S<(m:ℝ) :=
    ((le_max_right _ _).trans ((le_max_right (1/L) _).trans (le_max_right 2 _))).trans_lt (hN.trans_le hmR)
  have hs : 1≤L*(m:ℝ) := by
    have E := (div_lt_iff₀ hL).mp h1
    nlinarith only [E]
  have hg : (2*(k:ℝ)-1)*p/m<D := by
    apply (div_lt_iff₀ hmPos).mpr
    have E := (div_lt_iff₀ hD).mp h2
    nlinarith only [E]
  have hsize : (k:ℝ)≤S*(m:ℝ) := by
    have E := (div_lt_iff₀ hS).mp h3
    nlinarith only [E]
  exact generalK_argmax_large_components hp hk hm2 huv hv hvh hh ht.le hlarge hs hg hsize

#print axioms generalK_argmax_large_components
#print axioms generalK_argmax_eventual
end
end SparsePartition.RealPower
