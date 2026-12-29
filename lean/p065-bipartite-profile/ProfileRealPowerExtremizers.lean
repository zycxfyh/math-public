import ProfileRealPowerNorm

open scoped BigOperators
open SimpleGraph

namespace SparsePartition.RealPower
noncomputable section

/-- A balanced part containing the only left vertex of K_{1,km-1}
contains at least one right vertex when m >= 2. -/
theorem singleton_shore_cost_pos {p : ℝ} {k m : ℕ}
    (hm : 2 ≤ m) (t : Fin 1 ⊕ Fin (k*m-1) → Fin k) (ht : balanced m t) :
    0 < graphCost p (completeBipartiteGraph (Fin 1) (Fin (k*m-1))) t := by
  classical
  let i : Fin k := t (.inl (0 : Fin 1))
  have hl : 0 < leftCount t i := by
    change 0 < Fintype.card (Fiber (leftMap t) i)
    exact Fintype.card_pos_iff.mpr ⟨⟨0,rfl⟩⟩
  have hl' : leftCount t i ≤ 1 := by
    change Fintype.card (Fiber (leftMap t) i) ≤ 1
    simpa using Fintype.card_le_of_injective
      (fun x : Fiber (leftMap t) i => x.val) Subtype.val_injective
  have hsum := part_counts t i
  have hbal : fiberCount t i = m := ht i
  have hr : 0 < rightCount t i := by omega
  have he : 0 < partEdges (completeBipartiteGraph (Fin 1) (Fin (k*m-1))) t i := by
    rw [complete_part_edges]
    exact Nat.mul_pos hl hr
  unfold graphCost
  apply Finset.sum_pos'
  · intro j _
    exact Real.rpow_nonneg (by positivity) _
  · exact ⟨i,Finset.mem_univ i,
      Real.rpow_pos_of_pos (by exact_mod_cast he) p⟩

/-- Positivity discharges the exact precondition of the existing real
power proper-subgraph theorem, for every positive k and m >= 2. -/
theorem bipartite_maximum_positive {p c : ℝ} {k m : ℕ}
    (hk : 0 < k) (hm : 2 ≤ m) (hp : 1 ≤ p)
    (hc : maximumValue p k m = some c) : 0 < c := by
  have hm0 : 0 < m := by omega
  have ha : 1 ≤ k*m := Nat.mul_pos hk hm0
  obtain ⟨d,hd,⟨t,ht,htd⟩,_⟩ := native_minimum (a:=1) hm0 hp ha
  have hpos := (singleton_shore_cost_pos (p:=p) hm t ht).trans_eq htd
  have hmem : d ∈ maxValues p k m :=
    List.mem_filterMap.mpr ⟨1,List.mem_range.mpr (by omega),hd⟩
  exact hpos.trans_le ((List.max?_eq_some_iff.mp hc).2 d hmem)

/-- Size-one parts contain no edges. This verifies why the positive
optimal cost premise cannot simply be omitted, even for p >= 1. -/
theorem singleton_parts_cost_zero {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    {p : ℝ} (hp : 1 ≤ p) {G : SimpleGraph (A ⊕ B)}
    (hG : G ≤ completeBipartiteGraph A B) (t : A ⊕ B → C)
    (ht : balanced 1 t) : graphCost p G t = 0 := by
  have hz (i : C) : partEdges (completeBipartiteGraph A B) t i = 0 := by
    rw [complete_part_edges]
    have hsum := part_counts t i
    have hbal : fiberCount t i = 1 := ht i
    have he : leftCount t i = 0 ∨ rightCount t i = 0 := by omega
    rcases he with h | h <;> simp [h]
  have hz' : graphCost p (completeBipartiteGraph A B) t = 0 := by
    simp [graphCost,hz,Real.zero_rpow (show p ≠ 0 by linarith)]
  exact le_antisymm ((graphCost_mono hp hG t).trans_eq hz') (graphCost_nonneg p G t)

/-- For singleton parts the original bipartite optimum is exactly zero. -/
theorem singleton_parts_maximum_zero {k : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    maximumValue p k 1 = some 0 := by
  obtain ⟨c,hc,_,a,ha,⟨t,ht,he⟩,_⟩ :=
    original_bipartite_maximum (k:=k) (m:=1) (by omega) hp
  have hz := singleton_parts_cost_zero hp (le_refl _) t ht
  have hc0 : c = 0 := he.symm.trans hz
  simpa [hc0] using hc

/-- The original norm's complete extremizer theorem is upgraded from
one implication with a positivity hypothesis to an exact iff under
the sharp elementary nondegenerate size guard. -/
theorem bipartite_norm_extremizer_iff {k m a : ℕ} {p c : ℝ}
    (hk : 0 < k) (hm : 2 ≤ m) (hp : 1 ≤ p)
    (ha : a ≤ k*m) {G : SimpleGraph (Fin a ⊕ Fin (k*m-a))}
    (hG : G ≤ completeBipartiteGraph (Fin a) (Fin (k*m-a)))
    (hc : maximumValue p k m = some c) :
    (∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t →
      c^(1/p:ℝ) ≤ graphNorm p G t) ↔
    G = completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧
      minimumValue p k m a = some c := by
  have hpos := bipartite_maximum_positive hk hm hp hc
  constructor
  · exact norm_extremizer_complete (by omega) hp ha hG hc hpos
  · rintro ⟨rfl,hmin⟩
    obtain ⟨d,hd,_,hall⟩ := native_minimum (by omega : 0<m) hp ha
    have he := Option.some.inj (hd.symm.trans hmin)
    subst d
    intro t ht
    exact (le_norm_iff hp hpos.le _ t).mpr (hall t ht)

#print axioms singleton_shore_cost_pos
#print axioms bipartite_maximum_positive
#print axioms singleton_parts_cost_zero
#print axioms singleton_parts_maximum_zero
#print axioms bipartite_norm_extremizer_iff
end
end SparsePartition.RealPower
