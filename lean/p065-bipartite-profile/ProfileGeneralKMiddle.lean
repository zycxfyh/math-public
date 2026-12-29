import ProfileGeneralKGrid
namespace SparsePartition.RealPower
noncomputable section

def generalMiddleCap (p : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)*((k:ℝ)/(((k:ℝ)+1)*interiorEndpointWeight k p))^p

/-- Actual, not relaxed, middle-shore minimum upper bound. -/
theorem general_middle_upper {p : ℝ} {k m a : ℕ}
    (hp : 3≤p) (hk : 4≤k) (hm : 0<m) (ha : m≤a) (ha2 : 2*a≤k*m) :
    ∃ c, minimumValue p k m a=some c ∧
      c≤partScale p m*(generalMiddleCap p k+((k:ℝ)-1)*p/m) := by
  let r := a/m
  let b := a%m
  let t := k-r
  have hmass : b+m*r=a := Nat.mod_add_div a m
  have hb : b<m := Nat.mod_lt _ hm
  have hr : 0<r := Nat.div_pos ha hm
  have hr2 : 2*r≤k := by
    by_contra! h
    have hmul := Nat.mul_lt_mul_of_pos_right h hm
    have hmul' : k*m<2*(m*r) := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hmul
    omega
  have ht : 2≤t := by dsimp [t]; omega
  have htK : t≤k-1 := by dsimp [t]; omega
  have hrT : 2≤r+1 := by omega
  have hrK : r+1≤k-1 := by omega
  have hrt : r+t=k := by dsimp [t]; omega
  have ha' : a=r*m+b := by rw [Nat.mul_comm r m]; omega
  have hkR : (4:ℝ)≤k := by exact_mod_cast hk
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hp0 : 0<p := by linarith
  have hscale := partScale_pos (p:=p) hm
  have hkap : 0≤generalMiddleCap p k := by
    unfold generalMiddleCap
    have hW := (generalK_strict_middle_cap hk hp).1
    positivity
  by_cases hb0 : b=0
  · have haa : a≤k*m := by omega
    obtain ⟨c,hcand,hmin,_,hall⟩ := exact_minimum hm (show 1≤p by linarith) haa
    have hval : (values p k m a).min?=some c :=
      List.min?_eq_some_iff.mpr ⟨values_iff.mpr hcand,fun d hd=>hmin d (values_iff.mp hd)⟩
    obtain ⟨x,hx,hcx⟩ := rounded_residual_realized (k:=k) (r:=r) (t:=t) (b:=b)
      (show 1≤p by linarith) (by omega : 0<t) hb hrt
    rw [←ha'] at hx
    have hc := (hall x hx).trans_eq hcx
    have hc0 : c≤0 := by
      simpa [generalBalancedScore,hb0,zero_cost (show 1≤p by linarith)] using hc
    refine ⟨c,by simp [minimumValue,haa,hval],hc0.trans ?_⟩
    exact mul_nonneg hscale.le (add_nonneg hkap (div_nonneg (mul_nonneg (by linarith) hp0.le) hmR.le))
  have hbpos : 0<b := by omega
  obtain ⟨c,hc,hS,hT⟩ := middle_minimum_two_balanced
    (r:=r) (t:=t) (b:=b) (m:=m) hp hr (by omega : 0<t) hbpos hb
  rw [hrt,←ha'] at hc
  let s := (t:ℝ)
  let w := ((r+1:ℕ):ℝ)
  let x := (b:ℝ)/s/m
  let y := ((m-b:ℕ):ℝ)/w/m
  have hs : 2≤s := by dsimp [s]; exact_mod_cast ht
  have hs' : s≤(k:ℝ)-1 := by
    dsimp [s]
    have H : (t:ℝ)≤((k-1:ℕ):ℝ) := by exact_mod_cast htK
    simpa only [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] using H
  have hw : 2≤w := by dsimp [w]; exact_mod_cast hrT
  have hw' : w≤(k:ℝ)-1 := by
    dsimp [w]
    have H : ((r+1:ℕ):ℝ)≤((k-1:ℕ):ℝ) := by exact_mod_cast hrK
    simpa only [Nat.cast_sub (by omega : 1≤k),Nat.cast_one] using H
  have hsW : s+w=(k:ℝ)+1 := by dsimp [s,w]; exact_mod_cast (show t+(r+1)=k+1 by omega)
  have hs0 : 0<s := by linarith
  have hw0 : 0<w := by linarith
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hy0 : 0≤y := by dsimp [y]; positivity
  have hbR : (b:ℝ)≤m := by exact_mod_cast hb.le
  have hmbR : ((m-b:ℕ):ℝ)≤m := by exact_mod_cast (Nat.sub_le m b)
  have hx1 : x≤1 := by
    dsimp [x]
    apply (div_le_iff₀ hmR).mpr
    rw [one_mul]
    apply (div_le_iff₀ hs0).mpr
    nlinarith only [hbR,mul_nonneg hmR.le (show 0≤s-1 by linarith)]
  have hy1 : y≤1 := by
    dsimp [y]
    apply (div_le_iff₀ hmR).mpr
    rw [one_mul]
    apply (div_le_iff₀ hw0).mpr
    nlinarith only [hmbR,mul_nonneg hmR.le (show 0≤w-1 by linarith)]
  have hxy : s*x+w*y=1 := by
    dsimp [x,y]
    rw [Nat.cast_sub hb.le]
    field_simp [hs0.ne',hw0.ne',hmR.ne'] <;> ring
  have hI := interior_cap_of_endpoint (k:=(k:ℝ)) (p:=p) (s:=s) (t:=w) (x:=x) (y:=y)
    (W:=interiorEndpointWeight k p) (by linarith) (by linarith) hs hs' hw hw' hsW hx0 hx1 hy0 hy1 hxy
    (generalK_strict_middle_cap hk hp).1 le_rfl
  change min (s*F 1 p x) (w*F 1 p y)≤generalMiddleCap p k at hI
  change c≤partScale p m*(s*F 1 p x+s*p/m) at hS
  change c≤partScale p m*(w*F 1 p y+w*p/m) at hT
  have herrS : s*p/m≤((k:ℝ)-1)*p/m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs' hp0.le) hmR.le
  have herrT : w*p/m≤((k:ℝ)-1)*p/m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw' hp0.le) hmR.le
  refine ⟨c,hc,?_⟩
  rcases le_total (s*F 1 p x) (w*F 1 p y) with h|h
  · rw [min_eq_left h] at hI
    exact hS.trans (mul_le_mul_of_nonneg_left (add_le_add hI herrS) hscale.le)
  · rw [min_eq_right h] at hI
    exact hT.trans (mul_le_mul_of_nonneg_left (add_le_add hI herrT) hscale.le)

#print axioms general_middle_upper
end
end SparsePartition.RealPower
