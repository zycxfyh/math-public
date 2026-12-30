import ProfileRealPowerNative
open scoped BigOperators
open Set
namespace SparsePartition.RealPower
noncomputable section

/-- At p>=1, factorization remains true at zero. -/
lemma cutDefect_pow_factor {p x : ℝ} (hp : 1≤p) (hx : 0≤x) :
    x^p=x^(p-1)*x := by
  by_cases h : x=0
  · subst x
    simp [Real.zero_rpow (show p≠0 by linarith)]
  have hpos : 0<x := lt_of_le_of_ne hx (Ne.symm h)
  calc
    x^p=x^((p-1)+1) := by congr 1; ring
    _=x^(p-1)*x^ (1:ℝ) := Real.rpow_add hpos _ _
    _=_ := by rw [Real.rpow_one]

/-- Uniform loss of a missing edge uses only the original part score;
the exponent p=1 and a zero complete-cross part are both covered. -/
lemma cutDefect_loss {p q z : ℝ} (hp : 1≤p) (hz : 0≤z) (hzq : z≤q) :
    (q-z)^p≤q^p-q^(p-1)*z := by
  have hx : 0≤q-z := sub_nonneg.mpr hzq
  have hq : 0≤q := hz.trans hzq
  have hle : q-z≤q := by linarith
  calc
    (q-z)^p=(q-z)^(p-1)*(q-z) := cutDefect_pow_factor hp hx
    _≤q^(p-1)*(q-z) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx hle (by linarith : 0≤p-1)) hx
    _=q^p-q^(p-1)*z := by rw [cutDefect_pow_factor hp hq]; ring

/-- Gain from a same-shore edge, using the cap on the ACTUAL final part
rather than the complete-cut part with additional edges. -/
lemma cutDefect_gain {p x h L : ℝ} (hp : 1≤p) (hx : 0≤x)
    (hh : 0≤h) (hL : x+h≤L) :
    (x+h)^p≤x^p+p*L^(p-1)*h := by
  by_cases he : h=0
  · subst h; simp
  have hpos : 0<h := lt_of_le_of_ne hh (Ne.symm he)
  have hxy : x<x+h := by linarith
  obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ=>t^p) (fun t=>p*t^(p-1)) hxy
    (fun v _=>(Real.continuousAt_rpow_const v p (Or.inr (by linarith))).continuousWithinAt)
    (fun _ _=>Real.hasDerivAt_rpow_const (Or.inr hp))
  have hu0 : 0≤u := by linarith [hu.1]
  have huL : u≤L := hu.2.le.trans hL
  have hs := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hu0 huL (by linarith : 0≤p-1)) (by linarith : 0≤p)
  rw [heq,show x+h-x=h by ring] at hs
  have H := (div_le_iff₀ hpos).mp hs
  linarith only [H]

lemma cutDefect_part_bound {p q z h w L : ℝ} (hp : 1≤p)
    (hz : 0≤z) (hzq : z≤q) (hh : 0≤h) (hw : w=q-z+h) (hL : w≤L) :
    w^p≤q^p-q^(p-1)*z+p*L^(p-1)*h := by
  have H := cutDefect_loss hp hz hzq
  have K := cutDefect_gain (L:=L) hp (sub_nonneg.mpr hzq) hh (by rw [←hw]; exact hL)
  rw [hw]
  linarith only [H,K]

/-- Finite deterministic averaging engine. The actual graph proof must
 supply every identity and bound in this statement using native edges. -/
theorem cutDefect_finite_orbit {S I : Type*} [Fintype S] [Nonempty S]
    [Fintype I] {p D E L : ℝ} (hp : 1≤p) (hL0 : 0≤L) (Q : I→ℝ)
    (Z H P : S→I→ℝ) (hQ : ∀ i,0≤Q i)
    (hZ : ∀ s i,0≤Z s i ∧ Z s i≤Q i) (hH : ∀ s i,0≤H s i)
    (hP : ∀ s i,P s i=Q i-Z s i+H s i)
    (hCap : ∀ s i,P s i≤L) (hE : ∀ s,∑ i,H s i≤E)
    (hCount : ∀ i,∑ s,Z s i=D*Q i) :
    ∃ s,∑ i,(P s i)^p≤
      (1-D/(Fintype.card S:ℝ))*(∑ i,(Q i)^p)+p*L^(p-1)*E := by
  classical
  let C:=∑ i,(Q i)^p
  let loss (s : S):=∑ i,(Q i)^(p-1)*Z s i
  have hcount : ∑ s,loss s=D*C := by
    unfold loss
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,hCount]
    calc
      _ = ∑ i,D*(Q i)^p := by
        apply Finset.sum_congr rfl
        intro i _
        rw [cutDefect_pow_factor hp (hQ i)]
        ring
      _ = _ := by rw [Finset.mul_sum]
  obtain ⟨s,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset S) loss
    Finset.univ_nonempty
  have hsum : ∑ t,loss t≤(Fintype.card S:ℝ)*loss s := by
    calc
      _ ≤ ∑ _t : S,loss s := Finset.sum_le_sum (fun t _=>hmax t (Finset.mem_univ t))
      _ = _ := by simp [nsmul_eq_mul]
  rw [hcount] at hsum
  have hN : (0:ℝ)<(Fintype.card S:ℝ) := by exact_mod_cast Fintype.card_pos
  have hLoss : D*C/(Fintype.card S:ℝ)≤loss s :=
    (div_le_iff₀ hN).mpr (by simpa [mul_comm] using hsum)
  have hMult := mul_le_mul_of_nonneg_left (hE s)
    (mul_nonneg (by linarith : 0≤p) (Real.rpow_nonneg hL0 (p-1)))
  refine ⟨s,?_⟩
  calc
    ∑ i,(P s i)^p ≤ ∑ i,((Q i)^p-(Q i)^(p-1)*Z s i+p*L^(p-1)*H s i) :=
      Finset.sum_le_sum (fun i _=>cutDefect_part_bound hp (hZ s i).1 (hZ s i).2
        (hH s i) (hP s i) (hCap s i))
    _=C-loss s+p*L^(p-1)*(∑ i,H s i) := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,C,loss]
    _≤C-D*C/(Fintype.card S:ℝ)+p*L^(p-1)*E := by
      linarith only [hLoss,hMult]
    _=_ := by ring

#print axioms cutDefect_loss
#print axioms cutDefect_gain
#print axioms cutDefect_part_bound
#print axioms cutDefect_finite_orbit
end
end SparsePartition.RealPower