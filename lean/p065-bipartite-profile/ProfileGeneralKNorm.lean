import ProfileGeneralKTerminal
namespace SparsePartition.RealPower
noncomputable section

/-- The original Lp-norm normalization by n², with n=k*m.
This is derived from the verified powered maximum by continuity,
not from a new graph optimization or numerical root computation. -/
theorem generalK_norm_asymptotic {k : ℕ} {p ε : ℝ} (hk : 4≤k) (hp : 3≤p) (hε : 0<ε) :
    ∃ N : ℕ, 0<N ∧ ∀ m≥N, ∃ C, maximumValue p k m=some C ∧
      |C^(1/p:ℝ)/((↑(k*m):ℝ)^2)-g 1 ((k:ℝ)*generalUnit k p)/(k:ℝ)^2|<ε := by
  let K := (k:ℝ)
  let A := generalKLimit p k
  let u := generalUnit K p
  let f := fun x:ℝ=>x^(1/p:ℝ)/K^2
  have hkR : 4≤K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0<K := by linarith
  have hp0 : 0<p := by linarith
  have hcont : ContinuousAt f A :=
    (Real.continuousAt_rpow_const A (1/p) (Or.inr (by positivity))).div continuousAt_const (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨N,hN0,hN⟩ := generalK_bipartite_asymptotic hk hp hδ
  obtain ⟨hu0,huCap,_,h0cap,_⟩ := generalK_crossing_geometry hkR hp
  have hσ1 : K*u≤1 := by linarith [one_div_pos.mpr (show 0<K+1 by linarith)]
  have hg0 : 0≤g 1 (K*u) := g_nonneg_norm (mul_nonneg hk0.le hu0.le) hσ1
  have hAf : f A=g 1 (K*u)/K^2 := by
    dsimp [f,A,generalKLimit]
    change ((g 1 (K*u))^p)^(1/p:ℝ)/K^2=g 1 (K*u)/K^2
    rw [←Real.rpow_mul hg0,show p*(1/p)=1 by field_simp [hp0.ne'],Real.rpow_one]
  refine ⟨N,hN0,?_⟩
  intro m hm
  obtain ⟨C,hC,herr⟩ := hN m hm
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  obtain ⟨d,hd,_,a,ha,⟨t,ht,hdt⟩,_⟩ :=
    original_bipartite_maximum (k:=k) (p:=p) hm0 (by linarith)
  have heq := Option.some.inj (hd.symm.trans hC)
  have hC0 : 0≤C := by
    rw [←heq,←hdt]
    unfold graphCost
    exact Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (by positivity) _)
  have hD : 0<partScale p m := partScale_pos hm0
  have hCf : f (C/partScale p m)=C^(1/p:ℝ)/((↑(k*m):ℝ)^2) := by
    dsimp [f,partScale]
    rw [Real.div_rpow hC0 (Real.rpow_nonneg (by positivity : 0≤(m:ℝ)*m) _) (1/p)]
    have hP : (((m:ℝ)*m)^p)^(1/p:ℝ)=(m:ℝ)*m := by
      rw [←Real.rpow_mul (by positivity : 0≤(m:ℝ)*m),show p*(1/p)=1 by field_simp [hp0.ne'],Real.rpow_one]
    rw [hP]
    push_cast
    dsimp [K]
    have hkR0 : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    field_simp [hmR.ne',hkR0.ne'] <;> ring
  have hdist : dist (C/partScale p m) A<δ := by simpa only [Real.dist_eq,A] using herr
  have hh := hδ' hdist
  rw [Real.dist_eq,hCf,hAf] at hh
  exact ⟨C,hC,hh⟩

#print axioms generalK_norm_asymptotic
end
end SparsePartition.RealPower
