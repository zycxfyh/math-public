import ProfileOuterOrdinary
import ProfileInnerPowerPair
open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Actual strict small-mass exchange from the previously qualified
general-inner derivative theorem. There is no new calculus obligation. -/
theorem small_pair_step_five_halves {m x y : ℕ} {p : ℝ}
    (hp : (5:ℝ)/2≤p) (hm : 2*(x+y)≤m) (hxy : x+2≤y) :
    F m p (x+1:ℕ)+F m p (y-1:ℕ)<F m p x+F m p y := by
  let s:=x+y
  have hs0 : 0<s := by dsimp [s]; omega
  have hsR : 0<(s:ℝ) := by exact_mod_cast hs0
  have hmS : 2*s≤m := hm
  have hmR : 2*(s:ℝ)≤m := by exact_mod_cast hmS
  have hC : innerPairCutoff m s≤p :=
    (innerCurveCutoff_range (innerPairA_ge hsR hmR)).2.trans hp
  have hL : x<s/2 := by dsimp [s]; omega
  have H := innerStep_high_negative hmS hC hL
  unfold innerStep innerPair at H
  have hsum : (s:ℝ)-(x:ℝ)=y := by dsimp [s]; push_cast; ring
  have hsum' : (s:ℝ)-((x:ℝ)+1)=(y-1:ℕ) := by
    dsimp [s]
    rw [Nat.cast_sub (by omega : 1≤y),Nat.cast_one,Nat.cast_add]
    ring
  rw [hsum',hsum,←Nat.cast_succ] at H
  exact sub_neg.mp H

/-- An actual minimum coordinate and unit range determine the rounded
profile by the true total, without a choice of lexicographic optimizer. -/
lemma rounded_of_min_unit_range {k m a : ℕ} {x : Fin k→ℕ}
    (hk : 0<k) (hx : feasible m a x) {i : Fin k}
    (hlo : ∀ j, x i≤x j) (hhi : ∀ j, x j≤x i+1) :
    outerRoundedShape a x := by
  have hL : k*x i≤a := by
    have H := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k)))
      (f:=fun _=>x i) (g:=x) (fun j _=>hlo j)
    rw [sum_constant_on _ (fun _ : Fin k=>x i) _ (fun _ _=>rfl),hx.2] at H
    simpa using H
  have hR : a<k*(x i+1) := by
    have H := Finset.sum_lt_sum (s:=(Finset.univ : Finset (Fin k)))
      (f:=x) (g:=fun _=>x i+1) (fun j _=>hhi j)
      ⟨i,Finset.mem_univ i,by omega⟩
    rw [sum_constant_on _ (fun _ : Fin k=>x i+1) _ (fun _ _=>rfl),hx.2] at H
    simpa using H
  have hmass : a=x i*k+(a-k*x i) := by rw [Nat.mul_comm (x i) k]; omega
  have hrem : a-k*x i<k := by rw [Nat.mul_add,Nat.mul_one] at hR; omega
  have hd : a/k=x i := div_exact hk hrem hmass
  intro j
  rw [hd]
  have h1 := hlo j
  have h2 := hhi j
  omega

/-- Two-slot small residual case; the singleton / rounded transition for
a larger two-slot outer shore is not asserted. -/
theorem pair_small_ordinary_rounded {m a : ℕ} {p : ℝ} {x : Fin 2→ℕ}
    (hp : (5:ℝ)/2≤p) (ha : 2*a≤m) (hx : costOnlyMinimal m a p x) :
    outerRoundedShape a x := by
  classical
  have hsum : x 0+x 1=a := by simpa [Fin.sum_univ_two] using hx.1.2
  have hex (i j : Fin 2) (hij : i≠j) (h : x i+2≤x j) (hs : x i+x j=a) : False := by
    have H := small_pair_step_five_halves (m:=m) hp (by omega : 2*(x i+x j)≤m) h
    have HH := costOnly_pair hx hij (u:=x i+1) (v:=x j-1)
      (by have := hx.1.1 j; omega) (by have := hx.1.1 j; omega) (by omega)
    linarith only [H,HH]
  have h01 : x 1≤x 0+1 := by
    by_contra! H
    exact hex 0 1 (by decide) (by omega) hsum
  have h10 : x 0≤x 1+1 := by
    by_contra! H
    exact hex 1 0 (by decide) (by omega) (by omega)
  by_cases h : x 0≤x 1
  · exact rounded_of_min_unit_range (by decide) hx.1 (i:=0)
      (fun j=>by fin_cases j <;> simp_all) (fun j=>by fin_cases j <;> simp_all)
  · exact rounded_of_min_unit_range (by decide) hx.1 (i:=1)
      (fun j=>by fin_cases j <;> simp_all <;> omega) (fun j=>by fin_cases j <;> simp_all)

/-- All original outer minimizers, no cutoff and no size threshold.
The min/max observation generalizes the published three-slot method;
strict pair inequality is our already qualified five-halves theorem. -/
theorem outer_shape_no_cutoff {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hp : (5:ℝ)/2≤p) (hk : 3≤k) (hm : 0<m) (ha : a≤m)
    (hx : costOnlyMinimal m a p x) :
    outerRoundedShape a x ∨ outerSingletonShape a x := by
  classical
  have hp1 : 1≤p := by linarith
  have hk0 : 0<k := by omega
  have hn : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0,hk0⟩,Finset.mem_univ _⟩
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) x hn
  have hjle : x j≤a := by
    rw [←hx.1.2]
    exact Finset.single_le_sum (fun i _=>Nat.zero_le (x i)) (Finset.mem_univ j)
  by_cases hcase : m≤a+x j
  · right
    by_cases hj : x j=a
    · exact outer_singleton_of_one_mass hx.1.2 hj
    · have hjlt : x j<a := lt_of_le_of_ne hjle hj
      let R := (Finset.univ : Finset (Fin k)).erase j
      have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) x (Finset.mem_univ j)
      change (∑ i∈R,x i)+x j=∑ i,x i at hs
      rw [hx.1.2] at hs
      have hpick : ∃ i∈R,0<x i := by
        by_contra! H
        have he : ∑ i∈R,x i=0 := Finset.sum_eq_zero (fun i hi=>by have := H i hi; omega)
        omega
      obtain ⟨i,hi,hi0⟩ := hpick
      have hiA : x i≤x j := hmax i (Finset.mem_univ i)
      have hiM : x i<m := by omega
      have hprod : 0≤((a:ℝ)-x j)*((a:ℝ)+x j-m) :=
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hjle)) (sub_nonneg.mpr (by exact_mod_cast hcase))
      have hg : g m a≤g m (x j) := by unfold g; nlinarith only [hprod]
      have hg0 : 0≤g m a := by
        unfold g
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ha))
      have hF := Real.rpow_le_rpow hg0 hg (show 0≤p by linarith)
      have hFpos : 0<F m p (x i) := by
        unfold F g
        exact Real.rpow_pos_of_pos (mul_pos (by exact_mod_cast hi0)
          (sub_pos.mpr (by exact_mod_cast hiM))) _
      have hterm : F m p (x i)≤∑ l∈R,F m p (x l) :=
        Finset.single_le_sum (fun l _=>general_cost_nonneg (hx.1.1 l)) hi
      have hsc := Finset.sum_erase_add (Finset.univ : Finset (Fin k))
        (fun i=>F m p (x i)) (Finset.mem_univ j)
      change (∑ i∈R,F m p (x i))+F m p (x j)=cost m p x at hsc
      obtain ⟨y,hy,hys⟩ := outer_singleton_realized hk0 ha
      have hU := hx.2 y hy
      rw [outer_singleton_cost hp1 hys] at hU
      change F m p a≤F m p (x j) at hF
      exfalso
      linarith only [hF,hFpos,hterm,hsc,hU]
  · left
    obtain ⟨i,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) x hn
    have hgap : x j≤x i+1 := by
      by_contra! H
      have hij : i≠j := by rintro rfl; omega
      let R := (Finset.univ : Finset (Fin k)).erase j
      have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin k)) x (Finset.mem_univ j)
      change (∑ l∈R,x l)+x j=∑ l,x l at hs
      rw [hx.1.2] at hs
      have hB : (k-1)*x i≤∑ l∈R,x l := by
        have HH := Finset.sum_le_sum (s:=R) (f:=fun _=>x i) (g:=x)
          (fun l _=>hmin l (Finset.mem_univ l))
        rw [sum_constant_on R (fun _ : Fin k=>x i) _ (fun _ _=>rfl)] at HH
        simpa [R] using HH
      have hB2 := Nat.mul_le_mul_right (x i) (show 2≤k-1 by omega)
      have he := small_pair_step_five_halves (m:=m) hp (by omega : 2*(x i+x j)≤m) (by omega : x i+2≤x j)
      have he' := costOnly_pair hx hij (u:=x i+1) (v:=x j-1)
        (by have := hx.1.1 j; omega) (by have := hx.1.1 j; omega) (by omega)
      linarith only [he,he']
    exact rounded_of_min_unit_range hk0 hx.1
      (fun l=>hmin l (Finset.mem_univ l))
      (fun l=>(hmax l (Finset.mem_univ l)).trans hgap)

/-- Exact original fixed-shore all-size ordinary theorem, consuming the
old scorer, realizations and all-optimizer iff; no new candidate search. -/
theorem outer_quota_no_cutoff {k m a : ℕ} {p : ℝ}
    (hp : (5:ℝ)/2≤p) (hk : 3≤k) (hm : 0<m) (ha : a≤m) :
    minimumValue p k m a=some (generalOuterScore p k m a) ∧
      ∀ x : Fin k→ℕ, feasible m a x →
        (costOnlyMinimal m a p x ↔
          (outerRoundedShape a x ∧ generalBalancedScore p m k a≤F m p a) ∨
          (outerSingletonShape a x ∧ F m p a≤generalBalancedScore p m k a)) := by
  have hp1 : 1≤p := by linarith
  have hk0 : 0<k := by omega
  have hkm : m≤k*m := by simpa using Nat.mul_le_mul_right m hk0
  obtain ⟨c,_,_,⟨z,hz,hzc⟩,hall⟩ := exact_minimum hm hp1 (ha.trans hkm)
  have hopt : costOnlyMinimal m a p z := ⟨hz,by intro x hx; rw [hzc]; exact hall x hx⟩
  obtain ⟨y,hy,hys⟩ := outer_singleton_realized hk0 ha
  have hF := (hall y hy).trans_eq (outer_singleton_cost hp1 hys)
  have hB : c≤generalBalancedScore p m k a := by
    rcases eq_or_lt_of_le ha with hEq|hlt
    · subst a
      rw [full_cost m hp1] at hF
      have hd := Nat.div_lt_self hm (show 1<k by omega)
      exact hF.trans (add_nonneg
        (mul_nonneg (by positivity) (general_cost_nonneg (Nat.div_le_self m k)))
        (mul_nonneg (by positivity) (general_cost_nonneg (by omega : m/k+1≤m))))
    · obtain ⟨x,hx,hxc⟩ := rounded_residual_realized (r:=0) hp1 hk0 hlt (by simp : 0+k=k)
      simp only [Nat.zero_mul,zero_add] at hx
      exact (hall x hx).trans_eq hxc
  have hLower : generalOuterScore p k m a≤c := by
    rcases outer_shape_no_cutoff hp hk hm ha hopt with hr|hs
    · rw [←hzc,outer_rounded_cost hk0 hz hr]
      exact min_le_left _ _
    · rw [←hzc,outer_singleton_cost hp1 hs]
      exact min_le_right _ _
  have hC : c=generalOuterScore p k m a := le_antisymm (le_min hB hF) hLower
  have hv := (costOnly_minimum_iff hm hp1 hz).mp hopt
  rw [hzc,hC] at hv
  exact ⟨hv,outer_ordinary_iff_of_shapes hk0 hm hp1 hv
    (fun x h=>outer_shape_no_cutoff hp hk hm ha h)⟩

theorem outer_partitions_no_cutoff {k m a : ℕ} {p : ℝ}
    (hp : (5:ℝ)/2≤p) (hk : 3≤k) (hm : 0<m) (ha : a≤m) :
    minimumValue p k m a=some (generalOuterScore p k m a) ∧
      ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
        ((∀ w : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m w →
          graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q≤
            graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) w) ↔
          (outerRoundedShape a (leftCount q) ∧ generalBalancedScore p m k a≤F m p a) ∨
          (outerSingletonShape a (leftCount q) ∧ F m p a≤generalBalancedScore p m k a)) := by
  obtain ⟨hv,hq⟩ := outer_quota_no_cutoff hp hk hm ha
  exact ⟨hv,fun q hq' => outer_graph_all_iff_of_quota hq hq'⟩

#print axioms outer_quota_no_cutoff
#print axioms outer_partitions_no_cutoff
#print axioms small_pair_step_five_halves
#print axioms rounded_of_min_unit_range
#print axioms pair_small_ordinary_rounded
#print axioms outer_shape_no_cutoff
end
end SparsePartition.RealPower
