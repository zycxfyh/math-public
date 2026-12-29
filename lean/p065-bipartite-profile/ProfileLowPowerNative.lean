import ProfileLowPowerUniform
import ProfileExtremizers

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators
open SimpleGraph

/-- Exact transfer of the existing native integer p=2 cost to real powers. -/
lemma lowPower_graph_sq_cast {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] (G : SimpleGraph (A ⊕ B)) (part : A ⊕ B→C) :
    graphCost 2 G part=(SparsePartition.graphCost G part : ℝ) := by
  unfold graphCost SparsePartition.graphCost
  push_cast
  simp [Real.rpow_two]

lemma lowPower_part_edge_cap {a h : ℕ} (ha:a≤3*(2*h+1))
    (q : Fin a ⊕ Fin (3*(2*h+1)-a)→Fin 3) (hq:balanced (2*h+1) q) (i : Fin 3) :
    (partEdges (completeBipartiteGraph (Fin a) (Fin (3*(2*h+1)-a))) q i:ℝ)≤lowPowerMass h := by
  let x := leftCount q i
  have he := part_counts q i
  have hm := hq i
  have hx : x≤2*h+1 := by dsimp [x]; omega
  have hr : rightCount q i=2*h+1-x := by dsimp [x]; omega
  rw [complete_part_edges,hr,Nat.cast_mul,Nat.cast_sub hx]
  change g (2*h+1:ℕ) x≤lowPowerMass h
  have hm' : g (2*h+1:ℕ) h=lowPowerMass h := by
    unfold g lowPowerMass
    push_cast
    ring
  rw [←hm']
  by_cases hh : x≤h
  · exact lowPower_g_nat_mono hh (by omega)
  have hh' : 2*h+1-x≤h := by omega
  have h := lowPower_g_nat_mono (m:=2*h+1) hh' (by omega)
  rw [Nat.cast_sub hx] at h
  convert h using 1
  unfold g
  ring

lemma lowPower_sq_rate {p L x : ℝ} (hp:1≤p) (hp2:p≤2) (hx:0≤x) (hcap:x≤L) :
    x^2≤x^p*L^(2-p) := by
  by_cases h : x=0
  · subst x
    simp [Real.zero_rpow (show p≠0 by linarith)]
  have hx0 : 0<x := lt_of_le_of_ne hx (Ne.symm h)
  calc
    x^2=x^p*x^(2-p) := by rw [←Real.rpow_add hx0,show p+(2-p)=2 by ring,Real.rpow_two]
    _≤_ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hcap (by linarith)) (Real.rpow_nonneg hx _)

lemma lowPower_graph_norm_lower {h a : ℕ} {p : ℝ} (hh:0<h) (ha:a≤3*(2*h+1))
    (hp:1≤p) (hp2:p≤2)
    (q : Fin a ⊕ Fin (3*(2*h+1)-a)→Fin 3) (hq:balanced (2*h+1) q)
    (hcost:(lowPowerMass h)^2≤graphCost 2 (completeBipartiteGraph (Fin a) (Fin (3*(2*h+1)-a))) q) :
    (lowPowerMass h)^p≤graphCost p (completeBipartiteGraph (Fin a) (Fin (3*(2*h+1)-a))) q := by
  let G := completeBipartiteGraph (Fin a) (Fin (3*(2*h+1)-a))
  have hL : 0<lowPowerMass h := mul_pos (by exact_mod_cast hh) (by positivity)
  have hprod : 0<(lowPowerMass h)^(2-p) := Real.rpow_pos_of_pos hL _
  have hsum : graphCost 2 G q≤graphCost p G q*(lowPowerMass h)^(2-p) := by
    unfold graphCost
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Real.rpow_two]
    exact lowPower_sq_rate hp hp2 (by positivity) (lowPower_part_edge_cap ha q hq i)
  apply (le_of_mul_le_mul_right ?_ hprod)
  rw [←Real.rpow_add hL,show p+(2-p)=2 by ring,Real.rpow_two]
  exact hcost.trans hsum

/-- Consume, rather than repeat, the earlier exact p=2 all-odd theorem.
    For small odd part sizes it gives the complete interval of real exponents. -/
theorem lowPower_odd_small_global {h : ℕ} {p : ℝ} (hh:0<h) (h10:h≤10)
    (hp:1≤p) (hp2:p≤2) :
    maximumValue p 3 (2*h+1)=some ((lowPowerMass h)^p) := by
  have hm : 2≤2*h+1 := by omega
  have hprior := SparsePartition.tripartition_closed_maximum (m:=2*h+1) (by omega)
  obtain ⟨a,ha,_,hall⟩ := hprior.2
  have hcast : (SparsePartition.threeClosed (2*h+1):ℝ)=(lowPowerMass h)^2 := by
    rw [SparsePartition.threeClosed_odd,if_pos h10]
    unfold SparsePartition.f SparsePartition.q lowPowerMass
    push_cast
    ring
  have hnew (q : Fin a ⊕ Fin (3*(2*h+1)-a)→Fin 3) (hq:balanced (2*h+1) q) :
      (lowPowerMass h)^p≤graphCost p (completeBipartiteGraph (Fin a) (Fin (3*(2*h+1)-a))) q := by
    apply lowPower_graph_norm_lower hh ha hp hp2 q hq
    rw [lowPower_graph_sq_cast,←hcast]
    exact_mod_cast hall q hq
  apply maxValue_of_bounds (by omega) hp
  · intro b hb
    refine ⟨_,candidate_single (by omega : 0<2*h+1) hp hb,?_⟩
    have hcap := lowPower_pure_cap (m:=2*h+1) (b:=b%(2*h+1)) (by omega) hp (Nat.mod_lt _ (by omega))
    rw [show (2*h+1)/2=h by omega,lowPower_odd_pure_scale p h] at hcap
    exact hcap
  · refine ⟨a,ha,?_⟩
    intro d hd
    obtain ⟨x,hx,hxd⟩ := candidate_realized hp ha hd
    obtain ⟨q,hq,hqx,_⟩ := quota_balanced hx
    have h := hnew q hq
    rw [complete_cost p q _ hq,hqx,hxd] at h
    exact h

/-- Expose actual graph upper bound and complete graph attainment for new profile equalities. -/
theorem lowPower_original_global {m : ℕ} {p C : ℝ} (hm:0<m) (hp:1≤p)
    (hc:maximumValue p 3 m=some C) :
    (∀ a≤3*m,∀ G : SimpleGraph (Fin a ⊕ Fin (3*m-a)),
      G≤completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ∃ q : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m q ∧ graphCost p G q≤C) ∧
    (∃ a≤3*m,
      (∃ q : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m q ∧
        graphCost p (completeBipartiteGraph (Fin a) (Fin (3*m-a))) q=C) ∧
      ∀ q : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m q →
        C≤graphCost p (completeBipartiteGraph (Fin a) (Fin (3*m-a))) q) := by
  obtain ⟨d,hd,hu,hl⟩ := original_bipartite_maximum (k:=3) hm hp
  have he : d=C := Option.some.inj (hd.symm.trans hc)
  subst d
  exact ⟨hu,hl⟩

theorem lowPower_odd_large_at_center {h : ℕ} {p : ℝ} (hh:69≤h) (hp:1≤p) (hp2:p≤2) :
    (∀ a≤3*(2*h+1),∀ G : SimpleGraph (Fin a ⊕ Fin (3*(2*h+1)-a)),
      G≤completeBipartiteGraph (Fin a) (Fin (3*(2*h+1)-a)) →
      ∃ q : Fin a ⊕ Fin (3*(2*h+1)-a)→Fin 3, balanced (2*h+1) q ∧
        graphCost p G q≤lowPowerCenter p (2*h+1)) ∧
    (∃ q : Fin (3*h+1) ⊕ Fin (3*(2*h+1)-(3*h+1))→Fin 3,
      balanced (2*h+1) q ∧ graphCost p
        (completeBipartiteGraph (Fin (3*h+1)) (Fin (3*(2*h+1)-(3*h+1)))) q=lowPowerCenter p (2*h+1)) ∧
    ∀ q : Fin (3*h+1) ⊕ Fin (3*(2*h+1)-(3*h+1))→Fin 3,
      balanced (2*h+1) q → lowPowerCenter p (2*h+1)≤graphCost p
        (completeBipartiteGraph (Fin (3*h+1)) (Fin (3*(2*h+1)-(3*h+1)))) q := by
  have hu := (lowPower_original_global (by omega) hp (lowPower_odd_large_global hh hp hp2)).1
  have hc := lowPower_native_center (m:=2*h+1) hp hp2 (by omega)
  rw [show 2*h+1+(2*h+1)/2=3*h+1 by omega] at hc
  exact ⟨hu,hc⟩

#print axioms lowPower_odd_small_global
#print axioms lowPower_original_global
#print axioms lowPower_odd_large_at_center
end
end SparsePartition.RealPower
