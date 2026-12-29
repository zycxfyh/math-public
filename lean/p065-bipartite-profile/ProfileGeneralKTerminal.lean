import ProfileGeneralKBounds
namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

def generalKLimit (p:ℝ) (k:ℕ) : ℝ := F 1 p ((k:ℝ)*generalUnit k p)

/-- The explicit finite size gates imply the original exact maximum and
error, with both candidates genuine minima of complete bipartite graphs. -/
theorem generalK_large_components {p v h : ℝ} {k m : ℕ}
    (hp : 3≤p) (hk : 4≤k) (hm : 0<m)
    (huv : generalUnit k p<v) (hv : v<1/((k:ℝ)+1)) (hvh : 1/((k:ℝ)+1)<h) (hh : h<half)
    (ht : tangent p v h≤F 1 p h) (hlarge : (k:ℝ)*F 1 p v<F 1 p h)
    (hs : 1≤(v-generalUnit k p)*(m:ℝ))
    (hgap : (2*(k:ℝ)-1)*p/m≤generalKLimit p k-generalMiddleCap p k) :
    ∃ q j, k*q<m ∧ m/2≤j ∧ j≤k*q ∧
      generalBalancedScore p m k j≤F m p j ∧
      (j<k*q→F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) ∧
      maximumValue p k m=some (generalOuterMaximum p k m q j) ∧
      |generalOuterMaximum p k m q j/partScale p m-generalKLimit p k|≤(k:ℝ)*p/m := by
  have hkR : (4:ℝ)≤k := by exact_mod_cast hk
  have hvq : v≤quarter := hv.le.trans
    ((div_le_iff₀ (show 0<(k:ℝ)+1 by linarith)).mpr (by unfold quarter; linarith))
  obtain ⟨q,hT,hq,hqu,hqv,hmid,hend⟩ := general_cutoff_gates hp hk hm huv hv hs
  obtain ⟨j,hj0,hj,hB,hN⟩ := general_cross_exists hp (by omega) hm hT hq hqv hvq
    (hv.le.trans hvh.le) hh.le ht hlarge hmid
  let O := generalOuterMaximum p k m q j
  let A := generalKLimit p k
  have hP := partScale_pos (p:=p) hm
  obtain ⟨a,ha,hW⟩ := general_outer_floor_witness hp hk hm hT hq hqu
  have hcov := general_cross_controls hp (by omega : 0<k) hT hq hj0 hj hB hN ha
  have hOL : partScale p m*(A-(k:ℝ)*p/m)≤O := hW.trans hcov
  have hOU : O≤partScale p m*(A+(k:ℝ)*p/m) := by
    apply max_le
    · exact general_outer_uniform_upper hp hk hm (by omega : j<m)
    · have hcut : generalCut k q j≤k*q := min_le_right _ _
      exact general_outer_uniform_upper hp hk hm (by omega : generalCut k q j<m)
  have hMiddle : partScale p m*(generalMiddleCap p k+((k:ℝ)-1)*p/m)≤O := by
    apply (mul_le_mul_of_nonneg_left _ hP.le).trans hOL
    change generalMiddleCap p k+((k:ℝ)-1)*p/m≤A-(k:ℝ)*p/m
    change (2*(k:ℝ)-1)*p/m≤A-generalMiddleCap p k at hgap
    simp only [div_eq_mul_inv] at hgap ⊢
    nlinarith only [hgap]
  have hExact := general_cross_exact hp hk hm hT hq hqv hvq (hv.le.trans hvh.le) hh.le
    ht hlarge hj0 hj hB hN hend hMiddle
  have hOL' : A-(k:ℝ)*p/m≤O/partScale p m := by
    apply (le_div_iff₀ hP).mpr
    simpa [mul_comm] using hOL
  have hOU' : O/partScale p m≤A+(k:ℝ)*p/m := by
    apply (div_le_iff₀ hP).mpr
    simpa [mul_comm] using hOU
  have herr : |O/partScale p m-A|≤(k:ℝ)*p/m :=
    abs_le.mpr ⟨by linarith only [hOL'],by linarith only [hOU']⟩
  exact ⟨q,j,hT,hj0,hj,hB,hN,hExact,herr⟩

theorem generalK_eventual_exact {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ N : ℕ, 0<N ∧ ∀ m≥N, ∃ q j, k*q<m ∧ m/2≤j ∧ j≤k*q ∧
      generalBalancedScore p m k j≤F m p j ∧
      (j<k*q→F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) ∧
      maximumValue p k m=some (generalOuterMaximum p k m q j) ∧
      |generalOuterMaximum p k m q j/partScale p m-generalKLimit p k|≤(k:ℝ)*p/m := by
  obtain ⟨v,h,huv,hv,hvh,hh,ht,hlarge⟩ := generalK_cutoff_exists (show (4:ℝ)≤k by exact_mod_cast hk) hp
  let L := v-generalUnit k p
  let D := generalKLimit p k-generalMiddleCap p k
  have hL : 0<L := sub_pos.mpr huv
  have hD : 0<D := sub_pos.mpr (generalK_strict_middle_cap hk hp).2
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1:ℝ) (max (1/L) ((2*(k:ℝ)-1)*p/D)))
  have hNpos : 0<N := by
    have h1 : (1:ℝ)<N := (le_max_left _ _).trans_lt hN
    exact_mod_cast (show (0:ℝ)<N by linarith)
  refine ⟨N,hNpos,?_⟩
  intro m hm
  have hmR : (N:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<m := by omega
  have hmPos : 0<(m:ℝ) := by exact_mod_cast hm0
  have h1 : 1/L<(m:ℝ) :=
    ((le_max_left (1/L) ((2*(k:ℝ)-1)*p/D)).trans (le_max_right 1 _)).trans_lt (hN.trans_le hmR)
  have h2 : (2*(k:ℝ)-1)*p/D<(m:ℝ) :=
    ((le_max_right (1/L) ((2*(k:ℝ)-1)*p/D)).trans (le_max_right 1 _)).trans_lt (hN.trans_le hmR)
  have hs : 1≤L*(m:ℝ) := by
    have E := (div_lt_iff₀ hL).mp h1
    nlinarith only [E]
  have hg : (2*(k:ℝ)-1)*p/m≤D := by
    apply (div_le_iff₀ hmPos).mpr
    have E := (div_lt_iff₀ hD).mp h2
    nlinarith only [E]
  exact generalK_large_components hp hk hm0 huv hv hvh hh ht.le hlarge hs hg

/-- Actual original balanced-part graph objective, not only a scalar
optimization. Every finite subgraph of a complete bipartite graph is
bounded, and one of the exact adjacent outer shores attains the maximum. -/
theorem generalK_original_graph_eventual {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ N : ℕ, 0<N ∧ ∀ m≥N, ∃ q j C, C=generalOuterMaximum p k m q j ∧
      k*q<m ∧ m/2≤j ∧ j≤k*q ∧ generalBalancedScore p m k j≤F m p j ∧
      (j<k*q→F m p (j+1:ℕ)≤generalBalancedScore p m k (j+1)) ∧
      (∀ a≤k*m, ∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        ∃ t : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m t ∧ graphCost p G t≤C) ∧
      (∃ a≤k*m, (∃ t : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m t ∧
        graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) t=C) ∧
        ∀ t : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m t →
        C≤graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) t) ∧
      |C/partScale p m-generalKLimit p k|≤(k:ℝ)*p/m := by
  obtain ⟨N,hN0,hN⟩ := generalK_eventual_exact hk hp
  refine ⟨N,hN0,?_⟩
  intro m hm
  obtain ⟨q,j,hT,hj0,hj,hB,hNext,hmax,herr⟩ := hN m hm
  obtain ⟨C,hC,hu,hl⟩ := original_bipartite_maximum (k:=k) (p:=p) (by omega : 0<m) (by linarith)
  have he := Option.some.inj (hC.symm.trans hmax)
  subst C
  exact ⟨q,j,_,rfl,hT,hj0,hj,hB,hNext,hu,hl,herr⟩

theorem generalK_bipartite_asymptotic {k : ℕ} {p ε : ℝ} (hk : 4≤k) (hp : 3≤p) (hε : 0<ε) :
    ∃ N : ℕ, 0<N ∧ ∀ m≥N, ∃ C, maximumValue p k m=some C ∧
      |C/partScale p m-generalKLimit p k|<ε := by
  obtain ⟨N,hN0,hN⟩ := generalK_eventual_exact hk hp
  obtain ⟨J,hJ⟩ := exists_nat_gt ((k:ℝ)*p/ε)
  refine ⟨max N J,by omega,?_⟩
  intro m hm
  obtain ⟨q,j,_,_,_,_,_,hmax,herr⟩ := hN m ((le_max_left _ _).trans hm)
  have hmJ : (J:ℝ)≤m := by exact_mod_cast ((le_max_right N J).trans hm)
  have hm0 : 0<m := by omega
  have hsmall : (k:ℝ)*p/m<ε := by
    apply (div_lt_iff₀ (show 0<(m:ℝ) by exact_mod_cast hm0)).mpr
    have H := (div_lt_iff₀ hε).mp (hJ.trans_le hmJ)
    nlinarith only [H]
  exact ⟨_,hmax,herr.trans_lt hsmall⟩

#print axioms generalK_large_components
#print axioms generalK_eventual_exact
#print axioms generalK_original_graph_eventual
#print axioms generalK_bipartite_asymptotic
end
end SparsePartition.RealPower
