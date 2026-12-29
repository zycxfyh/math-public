import ProfilePowerMaximum
import ProfileRealPowerNorm

open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- The formula for every complete bipartite graph includes both a balanced
    partition attaining the minimum and a lower bound for all partitions. -/
theorem power_graph_minimum {p : ℝ} {m a : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (ha : a ≤ 3*m) :
    let C := powerProfile p m (min a (3*m-a))
    let G := completeBipartiteGraph (Fin a) (Fin (3*m-a))
    (∃ q : Fin a ⊕ Fin (3*m-a) → Fin 3, balanced m q ∧ graphCost p G q = C) ∧
      ∀ q : Fin a ⊕ Fin (3*m-a) → Fin 3, balanced m q → C ≤ graphCost p G q := by
  obtain ⟨c,hc,he,hl⟩ := native_minimum (show 0 < m by omega) (show 1 ≤ p by linarith) ha
  have h := Option.some.inj (hc.symm.trans (power_minimum_formula hp hm ha))
  subst c
  exact ⟨he,hl⟩

/-- The norm maximum over bipartite graphs is attained by a complete
    bipartite graph with one of the three specified smaller shore sizes. -/
theorem power_norm_certified {p : ℝ} {m j : ℕ} (hp : 3 ≤ p) (hm : 2 ≤ m)
    (hj : PowerCross p m j) :
    let C := (powerPeak p m j) ^ (1/p)
    (∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a ⊕ Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ∃ q : Fin a ⊕ Fin (3*m-a) → Fin 3, balanced m q ∧ graphNorm p G q ≤ C) ∧
    (∃ a, (a = m+m/2 ∨ a = j ∨ a = j+1) ∧ 2*a ≤ 3*m ∧
      (∃ q : Fin a ⊕ Fin (3*m-a) → Fin 3, balanced m q ∧
        graphNorm p (completeBipartiteGraph (Fin a) (Fin (3*m-a))) q = C) ∧
      ∀ q : Fin a ⊕ Fin (3*m-a) → Fin 3, balanced m q →
        C ≤ graphNorm p (completeBipartiteGraph (Fin a) (Fin (3*m-a))) q) := by
  have hp1 : 1 ≤ p := by linarith
  have hm0 : 0 < m := by omega
  obtain ⟨c,hc,hn,hu,_⟩ := original_norm_maximum (k:=3) hm0 hp1
  have he := Option.some.inj (hc.symm.trans (power_maximum_formula hp hm hj))
  subst c
  obtain ⟨a,hs,ha,hw⟩ := power_peak_witness hp hm hj
  obtain ⟨d,hd,⟨q,hq,hv⟩,hl⟩ := native_minimum hm0 hp1 (show a ≤ 3*m by omega)
  have he' := Option.some.inj (hd.symm.trans hw)
  rw [he'] at hv hl
  refine ⟨hu,a,hs,ha,⟨q,hq,?_⟩,?_⟩
  · simp [graphNorm,hv]
  · intro v hv'
    exact (le_norm_iff hp1 hn _ v).mpr (hl v hv')

#print axioms power_graph_minimum
#print axioms power_norm_certified
end
end SparsePartition.RealPower
