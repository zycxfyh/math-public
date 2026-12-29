import ProfileGeneralKAllExtremizers

open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- A genuinely proper bipartite graph can attain the zero objective
when every part is a singleton, so the positive guard matters. -/
theorem audit_zero_proper_extremizer {p : ℝ} (hp : 1 ≤ p) :
    let G : SimpleGraph (Fin 1 ⊕ Fin 1) := ⊥
    G ≠ completeBipartiteGraph (Fin 1) (Fin 1) ∧
      maximumValue p 2 1 = some 0 ∧
      (∃ t : Fin 1 ⊕ Fin 1 → Fin 2, balanced 1 t) ∧
      ∀ t : Fin 1 ⊕ Fin 1 → Fin 2, balanced 1 t → graphCost p G t = 0 := by
  dsimp
  refine ⟨?_,singleton_parts_maximum_zero hp,?_,
    fun t ht => singleton_parts_cost_zero hp bot_le t ht⟩
  · intro h
    have hEdge : (⊥ : SimpleGraph (Fin 1 ⊕ Fin 1)).Adj (.inl 0) (.inr 0) := by
      rw [h]
      simp [completeBipartiteGraph]
    simpa using hEdge
  · obtain ⟨_,_,⟨t,ht,_⟩,_⟩ := native_minimum (k:=2) (m:=1) (a:=1)
      (by omega) hp (by omega)
    exact ⟨t,ht⟩

/-- Positivity at a nondegenerate finite case, all real p >= 1,
with no external numerical comparison. -/
theorem audit_positive_small {p : ℝ} (hp : 1 ≤ p) :
    ∃ c, maximumValue p 1 2 = some c ∧ 0 < c := by
  obtain ⟨c,hc,_,_⟩ := original_bipartite_maximum (k:=1) (m:=2) (by omega) hp
  exact ⟨c,hc,bipartite_maximum_positive (by omega) (by omega) hp hc⟩

#print axioms singleton_shore_cost_pos
#print axioms bipartite_maximum_positive
#print axioms singleton_parts_cost_zero
#print axioms singleton_parts_maximum_zero
#print axioms bipartite_norm_extremizer_iff
#print axioms generalK_all_norm_extremizers_eventual
#print axioms audit_zero_proper_extremizer
#print axioms audit_positive_small
#check generalK_all_norm_extremizers_eventual
end
end SparsePartition.RealPower
