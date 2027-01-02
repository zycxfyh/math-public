import ConnectedSixAudit

namespace ConnectedSix
universe u
variable {V : Type u} (S : SimpleGraph V)

/-- The statement in terms of Mathlib's native bipartiteness predicate. -/
theorem bipartite_cubic_inflation [Fintype V] [DecidableRel S.Adj]
    (h : S.IsBipartite) (hd : ∀ v, S.degree v=3) :
    ∃ c : V→Bool, (∀ a b, S.Adj a b → c a ≠ c b) ∧
      HasConnectedSixPartition (inflateBipartite S c) := by
  obtain ⟨f,hf⟩ := h
  let c (v : V) : Bool := decide (f v=1)
  have hc (a b : V) (hab : S.Adj a b) : c a ≠ c b := by
    intro he
    have hne := hf hab
    change decide (f a=1) = decide (f b=1) at he
    have hh : (f a=1 ↔ f b=1) := by simpa using he
    apply hne
    apply Fin.ext
    by_cases ha : f a=1
    · have hb := hh.mp ha
      simp [ha,hb]
    · have hb : f b≠1 := fun h => ha (hh.mpr h)
      omega
  exact ⟨c,hc,original_bipartite_cubic_converse S c hc hd⟩

-- Independent consumer checks audited native theorem, without elaborating its construction.
#check cubic_incidence_converse
#check original_bipartite_cubic_converse
#check bipartite_cubic_inflation
#check orientedEdgeEquiv
#check splitVertex
#check flip_edge_cover
#check k33_partition
#check reject_one_edge

-- #print axioms cubic_incidence_converse
-- #print axioms original_bipartite_cubic_converse
-- #print axioms bipartite_cubic_inflation
-- #print axioms orientedEdgeEquiv
-- #print axioms splitVertex
-- #print axioms flip_vertex_involution
-- #print axioms flip_edge_cover
-- #print axioms k33_partition
-- #print axioms reject_one_edge
end ConnectedSix
