import ProfileAllShoreProfiles
open scoped BigOperators
open SimpleGraph Set
namespace SparsePartition.RealPower
noncomputable section

/-- At the symmetric half residual the previous derivative ratio reduces
to this rational function. All denominators are positive. -/
lemma fiveHalves_ratio_one {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    innerCurveRatio 1 u=(9-u^2)/(2*(3+u^2)) := by
  have hn : 0<1-u^2 := by
    nlinarith only [mul_pos (show 0<1-u by linarith) (show 0<1+u by linarith)]
  have hd : 0<3+u^2 := by positivity
  unfold innerCurveRatio
  norm_num only [one_pow,mul_one,show (2:ℝ)*1+1=3 by norm_num,show (3:ℝ)^2=9 by norm_num]
  field_simp [hn.ne',hd.ne'] <;> ring

/-- Reuse the old exact logarithmic slope identity; no new second
derivative or Taylor approximation. -/
lemma fiveHalves_log_positive_near_zero {p u : ℝ}
    (hp : 1≤p) (hu : 0<u) (hu1 : u<1)
    (hsmall : (2*p-1)*u^2<15-6*p) :
    0 < innerLogH 1 p u := by
  obtain ⟨v,hv,he⟩ := innerLog_slope (A:=1) (p:=p) (s:=0) le_rfl le_rfl hu hu1
  have hv1 := hv.2.trans hu1
  have hd : 0<2*(3+v^2) := by positivity
  have hdiff : v^2<u^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hv.2) (show 0<u+v by linarith [hv.1])]
  have hh := (mul_lt_mul_of_pos_left hdiff (show 0<2*p-1 by linarith)).trans hsmall
  have hQ : p-1 < innerCurveRatio 1 v := by
    rw [fiveHalves_ratio_one hv.1.le hv1]
    apply (lt_div_iff₀ hd).mpr
    nlinarith only [hh]
  have hD : 0 < innerLogHD 1 p v := by
    rw [innerLogHD_eq le_rfl hv.1.le hv1]
    exact mul_pos (innerLogRD_pos le_rfl hv.1.le hv1) (sub_pos.mpr hQ)
  rw [he,innerLogH_zero,sub_zero,sub_zero] at hD
  have H := (lt_div_iff₀ hu).mp hD
  simpa using H

/-- For every sufficiently large n the *last* inward central step is
strictly increasing for this exponent. -/
theorem fiveHalves_central_step_positive {p : ℝ} {n : ℕ}
    (hp : 1≤p) (hn : 2≤n)
    (hcut : 2*p-1<(15-6*p)*(n:ℝ)^2) :
    0 < innerStep (4*n) (2*n) p (n-1) := by
  obtain ⟨x,hx,hxe⟩ := innerStep_slope (4*n) (2*n) hp (n-1)
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hxL : (n:ℝ)-1<x := by
    simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_one] using hx.1
  have hxU : x<(n:ℝ) := by
    have H := hx.2
    rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at H
    linarith
  have hx0 : 0<x := by linarith [show (2:ℝ)≤n by exact_mod_cast hn]
  let m : ℝ := ((4*n:ℕ):ℝ)
  let b : ℝ := ((2*n:ℕ):ℝ)
  let u := innerPairU b x
  have hm : m=4*(n:ℝ) := by dsimp [m]; push_cast; ring
  have hb : b=2*(n:ℝ) := by dsimp [b]; push_cast; ring
  have hA : innerPairA m b=1 := by
    unfold innerPairA
    rw [hm,hb]; field_simp [hnR.ne'] <;> ring
  have hU : u=((n:ℝ)-x)/n := by
    dsimp [u,innerPairU]
    rw [hb]; field_simp [hnR.ne'] <;> ring
  have hu : 0<u := by rw [hU]; exact div_pos (sub_pos.mpr hxU) hnR
  have huN : u<1/(n:ℝ) := by
    rw [hU]
    exact div_lt_div_of_pos_right (by linarith) hnR
  have hu1 : u<1 := huN.trans_le ((div_le_iff₀ hnR).mpr (by
    simp only [one_mul]
    exact_mod_cast (show 1≤n by omega)))
  have huMul : u*(n:ℝ)<1 := (lt_div_iff₀ hnR).mp huN
  have huSquare : u^2*(n:ℝ)^2<1 := by
    nlinarith only [mul_pos (sub_pos.mpr huMul) (show 0<1+u*n by positivity)]
  have huSmall : (2*p-1)*u^2<15-6*p := by
    have HH : ((2*p-1)*u^2)*(n:ℝ)^2<(15-6*p)*(n:ℝ)^2 := by
      calc
       _ = (2*p-1)*(u^2*(n:ℝ)^2) := by ring
       _ < (2*p-1)*1 := mul_lt_mul_of_pos_left huSquare (by linarith)
       _ = 2*p-1 := by ring
       _ < (15-6*p)*(n:ℝ)^2 := hcut
    by_contra! hh
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hh (pow_nonneg hnR.le 2))) HH
  have hLog := fiveHalves_log_positive_near_zero hp hu hu1 huSmall
  have hLog' : 0 < innerLogH (innerPairA m b) p (innerPairU b x) := by
    rw [hA]; exact hLog
  have hD := (innerPair_sign (m:=m) (b:=b) (p:=p) (x:=x) (by rw [hm,hb]; linarith)
    hp hx0 (by rw [hb]; linarith)).2.mpr hLog'
  rw [←hxe]
  exact hD

private def fiveHalvesAdverse (n : ℕ) (i : Fin 3) : ℕ :=
  if i=0 then 4*n else if i=1 then n-1 else n+1

lemma fiveHalvesAdverse_feasible {n : ℕ} (hn : 2≤n) :
    feasible (4*n) (6*n) (fiveHalvesAdverse n) := by
  constructor
  · intro i; fin_cases i <;> simp [fiveHalvesAdverse] <;> omega
  · simp [fiveHalvesAdverse,Fin.sum_univ_succ] <;> omega

lemma fiveHalves_central_profile {p : ℝ} {n : ℕ} (hn : 2≤n) :
    allShoreScore p 3 (4*n) (6*n)=2*F (4*n:ℕ) p n := by
  have hmod : (6*n)%(4*n)=2*n := by
    have hd : (6*n)/(4*n)=1 := div_exact (b:=2*n) (by omega) (by omega) (by omega)
    have he := Nat.mod_add_div (6*n) (4*n)
    rw [hd,Nat.mul_one] at he
    omega
  have hd : (6*n)/(4*n)=1 := div_exact (b:=2*n) (by omega) (by omega) (by omega)
  unfold allShoreScore
  rw [hmod,if_neg (by omega : 2*n≠0),if_neg (by omega : ¬6*n≤4*n),
    if_neg (by omega : ¬3*(4*n)-6*n≤4*n),hd]
  have hb : 4*n-2*n=2*n := by omega
  simp only [Nat.reduceSub,Nat.reduceAdd,hb,min_self]
  unfold generalBalancedScore
  rw [show 2*n%2=0 by omega,show 2*n/2=n by omega]
  norm_num

theorem fiveHalves_fixed_p_eventual_counterexample {p : ℝ}
    (hp : 1≤p) (hp' : p<5/2) :
    ∃ N : ℕ, 2≤N ∧ ∀ n≥N,
      ∃ q : Fin (6*n) ⊕ Fin (3*(4*n)-6*n)→Fin 3, balanced (4*n) q ∧
      graphCost p (completeBipartiteGraph (Fin (6*n)) (Fin (3*(4*n)-6*n))) q<
        allShoreScore p 3 (4*n) (6*n) ∧
      minimumValue p 3 (4*n) (6*n)≠some (allShoreScore p 3 (4*n) (6*n)) := by
  have hden : 0<15-6*p := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2:ℝ) ((2*p-1)/(15-6*p)))
  have hN2 : 2≤N := by
    exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hN))
  refine ⟨N,hN2,?_⟩
  intro n hn
  have hn2 := hN2.trans hn
  have hcut0 : (2*p-1)/(15-6*p)<(n:ℝ) :=
    ((le_max_right _ _).trans_lt hN).trans_le (by exact_mod_cast hn)
  have hcut' := (div_lt_iff₀ hden).mp hcut0
  have hnSq : (n:ℝ)≤(n:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(n:ℝ) by positivity)
      (show 0≤(n:ℝ)-1 by linarith [show (2:ℝ)≤n by exact_mod_cast hn2])]
  have hcut : 2*p-1<(15-6*p)*(n:ℝ)^2 := by
    calc
      _ < (n:ℝ)*(15-6*p) := hcut'
      _ = (15-6*p)*n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnSq hden.le
  have hs := fiveHalves_central_step_positive hp hn2 hcut
  have hf := fiveHalvesAdverse_feasible hn2
  have hc : cost (4*n) p (fiveHalvesAdverse n)<allShoreScore p 3 (4*n) (6*n) := by
    rw [fiveHalves_central_profile hn2]
    unfold innerStep innerPair at hs
    rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at hs
    have hplus : (n:ℝ)-1+1=n := by ring
    rw [hplus] at hs
    push_cast at hs
    have hb1 : 2*(n:ℝ)-n=n := by ring
    have hb2 : 2*(n:ℝ)-((n:ℝ)-1)=n+1 := by ring
    rw [hb1,hb2] at hs
    have hcost : cost (4*n) p (fiveHalvesAdverse n)=
        F (4*n:ℕ) p (n-1:ℕ)+F (4*n:ℕ) p (n+1:ℕ) := by
      have hfull : F (4 * (n:ℝ)) p (4*(n:ℝ))=0 := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using full_cost (4*n) hp
      norm_num [cost,fiveHalvesAdverse,Fin.sum_univ_succ,hfull]
    rw [hcost,Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    push_cast
    linarith only [hs]
  obtain ⟨q,hq,hqx,_⟩ := quota_balanced hf
  refine ⟨q,hq,?_,?_⟩
  · rw [complete_cost p q (4*n) hq,hqx]
    exact hc
  · intro H
    exact (not_lt_of_ge (outer_value_lower (by omega) hp hf H)) hc

theorem fiveHalves_uniform_threshold_iff {p : ℝ} (hp : 1≤p) :
    (∀ k m a : ℕ, 3≤k → 0<m → a≤k*m →
      minimumValue p k m a=some (allShoreScore p k m a)) ↔ 5/2≤p := by
  constructor
  · intro H
    by_contra! h
    obtain ⟨N,hN,hcontra⟩ := fiveHalves_fixed_p_eventual_counterexample hp h
    obtain ⟨_,_,_,hc⟩ := hcontra N le_rfl
    exact hc (H 3 (4*N) (6*N) (by decide) (by omega) (by omega))
  · intro h k m a hk hm ha
    exact (all_shore_quota_five_halves hk hm h ha).1

#print axioms fiveHalves_ratio_one
#print axioms fiveHalves_log_positive_near_zero
#print axioms fiveHalves_central_step_positive
#print axioms fiveHalves_fixed_p_eventual_counterexample
#print axioms fiveHalves_uniform_threshold_iff
end
end SparsePartition.RealPower
