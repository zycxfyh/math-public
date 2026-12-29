/- Independent statement with the connected edge sets written out. -/
import Combined646
set_option autoImplicit false

namespace ConnectedEdgePartitions.Audit646

theorem explicit_counterexample (s : ℕ) (hs : 646 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 3 ∧ IsVertexConnected 3 G ∧ G.IsEdgeConnected 3 ∧
      G.edgeSet.ncard = (if s % 3 = 0 then 215 else 219) * s ∧
      ¬ ∃ (k : ℕ) (P : Fin k → G.Subgraph),
        (∀ i, (P i).Connected) ∧ (Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
        (⋃ i, (P i).edgeSet) = G.edgeSet ∧
        (∀ i : Fin k, (i : ℕ) + 1 < k → (P i).edgeSet.ncard = s) ∧
        (∀ i : Fin k, (i : ℕ) + 1 = k → 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) := by
  obtain ⟨V,hV,G,hG,h3,hv,he,hc,hn⟩ := exists_cubic_graph_without_partition_ge646 s hs
  refine ⟨V,hV,G,hG,h3,hv,he,hc,?_⟩
  rintro ⟨k,P,h1,h2,h3',h4,h5⟩
  exact hn ⟨k,P,⟨h1,h2,h3',h4,h5⟩⟩

/-- The guard fails just below the uniform tail and changes branch at 648. -/
theorem boundary :
    ¬ MixedEnough 645 ∧ MixedEnough 646 ∧ MixedEnough 647 ∧ MixedEnough 648 ∧
    ¬ Enough 648 ∧ ModZero.Enough 648 ∧ Enough 646 ∧ Enough 647 ∧
    219 * 646 = 141474 ∧ 219 * 647 = 141693 ∧ 215 * 648 = 139320 := by
  unfold MixedEnough Enough ModZero.Enough
  decide

/-- A constant 215 multiplier cannot work for every residue in the cubic case. -/
theorem reject_constant_215 (s : ℕ) (h : s % 3 ≠ 0) : ¬ 3 ∣ 2 * (215 * s) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

#print axioms explicit_counterexample
#print axioms boundary
#print axioms reject_constant_215
end ConnectedEdgePartitions.Audit646
