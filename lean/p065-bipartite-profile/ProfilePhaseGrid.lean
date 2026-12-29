import ProfilePhaseSupport
import ProfilePhaseCenter

namespace SparsePartition.RealPower
noncomputable section
open Set

lemma phase_secant {p a b v h x : ℝ} (hp : 3≤p)
    (ha : 0≤a) (hab : a<b) (hb : b≤v) (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (hend : tangent p v h≤F 1 p h) (hx : 0≤x) (hxh : x≤h)
    (hgrid : x≤a ∨ b≤x) :
    F 1 p a+(x-a)*((F 1 p b-F 1 p a)/(b-a))≤F 1 p x := by
  obtain ⟨c,hc,he⟩ := normalized_mvt (show 1≤p by linarith) hab
  have hda := phase_D_mono hp ha hc.1.le (hc.2.le.trans (hb.trans hv))
  have hdb := phase_D_mono hp (ha.trans hc.1.le) hc.2.le (hb.trans hv)
  rw [he] at hda hdb
  rcases hgrid with hxA|hxB
  · have hn := mul_le_mul_of_nonpos_left hda (sub_nonpos.mpr hxA)
    have ht := phase_tangent_support hp ha (hab.le.trans hb) hv hvh hh hend hx hxh
    unfold tangent at ht
    linarith
  · have hs : (b-a)*((F 1 p b-F 1 p a)/(b-a))=F 1 p b-F 1 p a := by
      field_simp [ne_of_gt (sub_pos.mpr hab)]
    have hn := mul_le_mul_of_nonneg_left hdb (sub_nonneg.mpr hxB)
    have ht := phase_tangent_support hp (ha.trans hab.le) hb hv hvh hh hend hx hxh
    unfold tangent at ht
    linarith [show (x-a)*((F 1 p b-F 1 p a)/(b-a)) =
      (x-b)*((F 1 p b-F 1 p a)/(b-a))+(b-a)*((F 1 p b-F 1 p a)/(b-a)) by ring]

lemma phase_F_mono {p x y : ℝ} (hp : 1≤p) (hx : 0≤x) (hxy : x≤y) (hy : y≤half) :
    F 1 p x≤F 1 p y := by
  rcases eq_or_lt_of_le hxy with rfl|h
  · exact le_rfl
  · exact (low_strict (m:=1) hp hx h (by unfold half at hy; linarith)).le

-- All integer low triples. A large coordinate alone already costs more than
-- the rounded triple. Otherwise use the genuine adjacent grid support.
theorem phase_threeBalanced_lower {p v h : ℝ} {m q a x y z : ℕ} (hp : 3≤p)
    (hm : 2≤m) (hq : 4*q≤m) (hqv : (q:ℝ)/m≤v)
    (hv : v≤quarter) (hvh : v≤h) (hh : h≤half)
    (ht : tangent p v h≤F 1 p h) (hlarge : 3*F 1 p v≤F 1 p h)
    (ha : a≤3*q) (hs : x+y+z=a) (hx : 2*x≤m) (hy : 2*y≤m) (hz : 2*z≤m) :
    threeBalanced p m a≤F m p x+F m p y+F m p z := by
  let d:=a/3
  let e:=a%3
  let A : ℝ := (d:ℝ)/m
  let B : ℝ := ((d:ℝ)+1)/m
  let X : ℝ := (x:ℝ)/m
  let Y : ℝ := (y:ℝ)/m
  let Z : ℝ := (z:ℝ)/m
  let C : ℝ := ((3-e:ℕ):ℝ)*F 1 p A+(e:ℝ)*F 1 p B
  have hp1 : 1≤p := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have he : e<3 := by dsimp [e]; omega
  have hD : d≤q := by dsimp [d]; omega
  have hD' : e≠0→d+1≤q := by dsimp [d,e]; omega
  have hA : A≤v := ((div_le_div_iff_of_pos_right hmR).mpr (by exact_mod_cast hD)).trans hqv
  have hB : e≠0→B≤v := fun he0=>
    ((div_le_div_iff_of_pos_right hmR).mpr (by exact_mod_cast hD' he0)).trans hqv
  have hvhalf : v≤half := hvh.trans hh
  have h0v : 0≤v := (by positivity : 0≤A).trans hA
  have hX : X≤half := by
    unfold X half
    apply (div_le_iff₀ hmR).mpr
    have h : 2*(x:ℝ)≤m := by exact_mod_cast hx
    linarith
  have hY : Y≤half := by
    unfold Y half
    apply (div_le_iff₀ hmR).mpr
    have h : 2*(y:ℝ)≤m := by exact_mod_cast hy
    linarith
  have hZ : Z≤half := by
    unfold Z half
    apply (div_le_iff₀ hmR).mpr
    have h : 2*(z:ℝ)≤m := by exact_mod_cast hz
    linarith
  have hx0 : 0≤X := by dsimp [X]; positivity
  have hy0 : 0≤Y := by dsimp [Y]; positivity
  have hz0 : 0≤Z := by dsimp [Z]; positivity
  have hA0 : 0≤A := by dsimp [A]; positivity
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hFX : 0≤F 1 p X := Real.rpow_nonneg (g_nonneg_norm hx0 (by linarith [show half=(1:ℝ)/2 from rfl])) _
  have hFY : 0≤F 1 p Y := Real.rpow_nonneg (g_nonneg_norm hy0 (by linarith [show half=(1:ℝ)/2 from rfl])) _
  have hFZ : 0≤F 1 p Z := Real.rpow_nonneg (g_nonneg_norm hz0 (by linarith [show half=(1:ℝ)/2 from rfl])) _
  have hCap : C≤3*F 1 p v := by
    have hA' := phase_F_mono hp1 hA0 hA hvhalf
    by_cases he0 : e=0
    · dsimp [C]
      rw [he0]
      norm_num
      linarith
    · have hB' := phase_F_mono hp1 hB0 (hB he0) hvhalf
      have h1 := mul_le_mul_of_nonneg_left hA' (show 0≤((3-e:ℕ):ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hB' (show 0≤(e:ℝ) by positivity)
      unfold C
      rw [Nat.cast_sub he.le] at h1 ⊢
      norm_num only [Nat.cast_ofNat] at h1 ⊢
      linarith only [h1,h2]
  have hC : C≤F 1 p X+F 1 p Y+F 1 p Z := by
    by_cases hxh : X≤h
    · by_cases hyh : Y≤h
      · by_cases hzh : Z≤h
        · have hmassNat : x+y+z=3*d+e := by dsimp [d,e] at *; omega
          have hmassCast : (x:ℝ)+(y:ℝ)+(z:ℝ)=3*(d:ℝ)+(e:ℝ) := by exact_mod_cast hmassNat
          have hmass : X+Y+Z=3*A+(e:ℝ)/m := by
            dsimp [X,Y,Z,A]
            field_simp [hmR.ne']
            linarith only [hmassCast]
          by_cases he0 : e=0
          · have h1 := phase_tangent_support hp hA0 hA hv hvh hh ht hx0 hxh
            have h2 := phase_tangent_support hp hA0 hA hv hvh hh ht hy0 hyh
            have h3 := phase_tangent_support hp hA0 hA hv hvh hh ht hz0 hzh
            have heq := congrArg (fun t:ℝ=>t*D 1 p A) hmass
            rw [he0] at heq
            norm_num only [Nat.cast_zero,zero_div,add_zero] at heq
            unfold tangent at h1 h2 h3
            unfold C
            rw [he0]
            norm_num
            linarith only [h1,h2,h3,heq]
          · have hab : A<B := (div_lt_div_iff_of_pos_right hmR).mpr (by linarith)
            have hgrid (w : ℕ) : (w:ℝ)/m≤A ∨ B≤(w:ℝ)/m := by
              rcases le_or_gt w d with h|h
              · exact Or.inl ((div_le_div_iff_of_pos_right hmR).mpr (by exact_mod_cast h))
              · exact Or.inr ((div_le_div_iff_of_pos_right hmR).mpr
                  (by exact_mod_cast (show d+1≤w by omega)))
            let L := (F 1 p B-F 1 p A)/(B-A)
            have h1 := phase_secant hp hA0 hab (hB he0) hv hvh hh ht hx0 hxh (hgrid x)
            have h2 := phase_secant hp hA0 hab (hB he0) hv hvh hh ht hy0 hyh (hgrid y)
            have h3 := phase_secant hp hA0 hab (hB he0) hv hvh hh ht hz0 hzh (hgrid z)
            change F 1 p A+(X-A)*L≤F 1 p X at h1
            change F 1 p A+(Y-A)*L≤F 1 p Y at h2
            change F 1 p A+(Z-A)*L≤F 1 p Z at h3
            have hAB : B-A=1/m := by dsimp [A,B]; ring
            have hL : (1/m:ℝ)*L=F 1 p B-F 1 p A := by
              dsimp [L]
              rw [←hAB]
              field_simp [ne_of_gt (sub_pos.mpr hab)]
            have heq := congrArg (fun t:ℝ=>t*L) hmass
            have heq' := congrArg (fun t:ℝ=>(e:ℝ)*t) hL
            unfold C
            rw [Nat.cast_sub he.le]
            norm_num only [Nat.cast_ofNat]
            simp only [div_eq_mul_inv] at heq heq'
            linarith only [h1,h2,h3,heq,heq']
        · have hmono := phase_F_mono hp1 (h0v.trans hvh) (le_of_not_ge hzh) hZ
          linarith only [hCap,hlarge,hmono,hFX,hFY]
      · have hmono := phase_F_mono hp1 (h0v.trans hvh) (le_of_not_ge hyh) hY
        linarith only [hCap,hlarge,hmono,hFX,hFZ]
    · have hmono := phase_F_mono hp1 (h0v.trans hvh) (le_of_not_ge hxh) hX
      linarith only [hCap,hlarge,hmono,hFY,hFZ]
  have hnormB : threeBalanced p m a=partScale p m*C := by
    change ((3-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p ((d:ℝ)+1)=_
    rw [scale_F (p:=p) hmR (by positivity : 0≤(d:ℝ)) (by exact_mod_cast (show d≤m by omega)),
      scale_F (p:=p) hmR (by positivity : 0≤(d:ℝ)+1)
        (by exact_mod_cast (show d+1≤m by omega))]
    unfold partScale C A B
    ring
  rw [hnormB,normalized_cost (show 0<m by omega) (show x≤m by omega),
    normalized_cost (show 0<m by omega) (show y≤m by omega),
    normalized_cost (show 0<m by omega) (show z≤m by omega)]
  change partScale p m*C≤partScale p m*F 1 p X+partScale p m*F 1 p Y+partScale p m*F 1 p Z
  have hmul := mul_le_mul_of_nonneg_left hC (partScale_pos (p:=p) (show 0<m by omega)).le
  linarith only [hmul]

#print axioms phase_threeBalanced_lower
end
end SparsePartition.RealPower
