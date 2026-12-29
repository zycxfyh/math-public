import WildRamseySandwich

namespace WildRamseyPolySandwich
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyOriginalDensity
open WildRamseyLeafTransfer WildRamseySandwich
noncomputable section
variable {Z Y X : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

/-- A true fixed-degree polynomial ordinary-Ramsey comparison gives
log-equivalence, not just the degree-one case from the leaf theorem.
Indices n denote original colour count n+1. The exponential lower bound
is supplied by the actual seed, not assumed for arbitrary graphs. -/
theorem poly_log_equivalence (H : SimpleGraph Z) (F : SimpleGraph X)
    (he : Embeds H F) (c d : ℕ) (hc : 0<c)
    (hR : ∀n,R F n≤c*(n+1)^d*R H n)
    (hExp : ∀n,2^n+1≤R H n) :
    Tendsto (fun n=>A H (n+1)/A F (n+1)) atTop (𝓝 1) := by
  let K : ℝ := Real.log (c:ℝ)+(d:ℝ)*Real.log 2
  let L (n : ℕ) : ℝ := K+(d:ℝ)*Real.log ((n+1:ℕ):ℝ)
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hK : 0≤K := add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤c by omega)))
    (mul_nonneg (by positivity) h2.le)
  have hL (n : ℕ) : 0≤L n := add_nonneg hK
    (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤n+1 by omega))))
  have hRH (n : ℕ) : 2≤R H n := by
    have hp : 1≤2^n := Nat.one_le_pow n 2 (by decide)
    have hh := hExp n
    omega
  have hRF (n : ℕ) : 2≤R F n := (hRH n).trans (copy_numbers F H he n).1
  have hAF (n : ℕ) : 0<A F n := Real.log_pos
    (by exact_mod_cast (show 1<R F n by have h:=hRF n;omega))
  have hmono (n : ℕ) : A H n≤A F n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<R H n by have h:=hRH n;omega)
    · exact_mod_cast (copy_numbers F H he n).1
  have hden (n : ℕ) : ((n+1:ℕ):ℝ)*Real.log 2≤A F (n+1) := by
    have hn := hExp (n+1)
    have hcast : (2:ℝ)^(n+1)≤(R H (n+1):ℝ) := by
      exact_mod_cast (show 2^(n+1)≤R H (n+1) by omega)
    have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^(n+1)) hcast
    rw [Real.log_pow] at hlog
    exact hlog.trans (hmono (n+1))
  have hdelta (n : ℕ) : A F (n+1)-A H (n+1)≤L n := by
    have hcast : (R F (n+1):ℝ)≤(c:ℝ)*((n+2:ℕ):ℝ)^d*(R H (n+1):ℝ) := by
      exact_mod_cast hR (n+1)
    have hcp : 0<(c:ℝ) := by exact_mod_cast hc
    have hnp : 0<((n+2:ℕ):ℝ) := by positivity
    have hrp : 0<(R H (n+1):ℝ) := by exact_mod_cast (show 0<R H (n+1) by have h:=hRH (n+1);omega)
    have hp : 0<(R F (n+1):ℝ) := by exact_mod_cast (show 0<R F (n+1) by have h:=hRF (n+1);omega)
    have hlog := Real.log_le_log hp hcast
    rw [Real.log_mul (ne_of_gt (mul_pos hcp (pow_pos hnp d))) (ne_of_gt hrp),
      Real.log_mul (ne_of_gt hcp) (ne_of_gt (pow_pos hnp d)),Real.log_pow] at hlog
    have hshift : ((n+2:ℕ):ℝ)≤2*((n+1:ℕ):ℝ) := by exact_mod_cast (show n+2≤2*(n+1) by omega)
    have hs := Real.log_le_log hnp hshift
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (ne_of_gt (by positivity : 0<((n+1:ℕ):ℝ)))] at hs
    have hd := mul_le_mul_of_nonneg_left hs (show 0≤(d:ℝ) by positivity)
    unfold A
    dsimp [L,K]
    linarith
  have hbound (n : ℕ) : 0≤1-A H (n+1)/A F (n+1) ∧
      1-A H (n+1)/A F (n+1)≤L n/(((n+1:ℕ):ℝ)*Real.log 2) := by
    have ha := hAF (n+1)
    have hdenp : 0<((n+1:ℕ):ℝ)*Real.log 2 := by positivity
    refine ⟨sub_nonneg.mpr ((div_le_one ha).mpr (hmono (n+1))),?_⟩
    calc
      _ = (A F (n+1)-A H (n+1))/A F (n+1) := by rw [sub_div,div_self (ne_of_gt ha)]
      _ ≤ L n/A F (n+1) := div_le_div_of_nonneg_right (hdelta n) ha.le
      _ ≤ _ := div_le_div_of_nonneg_left (hL n) hdenp (hden n)
  have hn' : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>by omega))
  have hnat : Tendsto (fun n : ℕ=>((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn'
  have hinv := tendsto_inv_atTop_zero.comp hnat
  have hkdiv : Tendsto (fun n : ℕ=>K/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hk : Tendsto (fun _ : ℕ=>K) atTop (𝓝 K) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using hk.mul hinv
  have hlogdivR : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlogdiv := hlogdivR.comp hnat
  have hdconst : Tendsto (fun _ : ℕ=>(d:ℝ)) atTop (𝓝 (d:ℝ)) := tendsto_const_nhds
  have hscaled : Tendsto (fun n : ℕ=>(d:ℝ)*Real.log ((n+1:ℕ):ℝ)/((n+1:ℕ):ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_div_assoc,mul_zero] using hdconst.mul hlogdiv
  have hp : Tendsto (fun n : ℕ=>L n/(((n+1:ℕ):ℝ)*Real.log 2)) atTop (𝓝 0) := by
    simpa only [L,div_mul_eq_div_div,add_div,add_zero,zero_div] using
      (hkdiv.add hscaled).div_const (Real.log 2)
  have hdef : Tendsto (fun n=>1-A H (n+1)/A F (n+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    · exact Eventually.of_forall (fun n=>(hbound n).1)
    · exact Eventually.of_forall (fun n=>(hbound n).2)
  have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using h1.sub hdef

/-- Fixed-degree polynomial closure for arbitrary finite graph copies
H ↪ G ↪ F. This also consumes finite products of linear same-colour
bounds, once their exact arithmetic is supplied. -/
theorem sandwich_poly_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y) (F : SimpleGraph X)
    (he : Embeds H G) (hgf : Embeds G F) (hedge : ∃x y,H.Adj x y)
    (c d : ℕ) (hc : 0<c) (hR : ∀n,R F n≤c*(n+1)^d*R H n)
    (hExp : ∀n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  have hHF : Embeds H F := by
    obtain ⟨f,hfi,hfa⟩ := he
    obtain ⟨g,hgi,hga⟩ := hgf
    exact ⟨g∘f,hgi.comp hfi,fun x y h=>hga _ _ (hfa x y h)⟩
  exact sandwich_of_log_equivalence H G F he hgf hedge hbase
    (poly_log_equivalence H F hHF c d hc hR hExp)

#print axioms poly_log_equivalence
#print axioms sandwich_poly_pointwise
end
end WildRamseyPolySandwich
