import OPL181ExpandedCoreSpan
import OPL181ExpandedEndpointSegment

namespace OPL181

/-- A valid step between coordinates is one actual unit edge. -/
theorem unitStep_address (c : ChainIndex) (j k : Nat)
    (hj : j≤chainLen c) (hk : k≤chainLen c) (h : unitStep j k) :
    ∃ i : Nat, UnitEdge c i (chainVertex c j) (chainVertex c k) := by
  rcases h with h|h
  · exact ⟨j,by omega,Or.inl ⟨rfl,by rw [h]⟩⟩
  · exact ⟨k,by omega,Or.inr ⟨by rw [h],rfl⟩⟩

/-- A valid unit-coordinate list maps to a chain of actual edges of the
    very same chain index; R is any relation containing those edges. -/
theorem unit_map_chain (c : ChainIndex) (R : ExpandedVertex → ExpandedVertex → Prop)
    (hR : ∀ u v, (∃ i : Nat, UnitEdge c i u v) → R u v) :
    ∀ q : List Nat, (∀ j∈q, j≤chainLen c) → q.IsChain unitStep →
      (q.map (chainVertex c)).IsChain R
  | [], _, _ => List.isChain_nil
  | [j], _, _ => List.isChain_singleton _
  | j::k::q, hb, hc => by
    obtain ⟨h,ht⟩ := List.isChain_cons_cons.mp hc
    exact List.isChain_cons_cons.mpr
      ⟨hR _ _ (unitStep_address c j k (hb j (by simp)) (hb k (by simp)) h),
        unit_map_chain c R hR (k::q) (fun i hi => hb i (List.mem_cons_of_mem _ hi)) ht⟩

theorem unit_map_core (c : ChainIndex) (hcore : c.val<26) (q : List Nat)
    (hb : ∀ j∈q, j≤chainLen c) (hc : q.IsChain unitStep) :
    (q.map (chainVertex c)).IsChain coreUnitAdj :=
  unit_map_chain c coreUnitAdj
    (by intro u v h; obtain ⟨i,hi⟩ := h; exact ⟨c,i,hcore,hi⟩) q hb hc

theorem unit_map_arm (c : ChainIndex) (harm : 26≤c.val) (q : List Nat)
    (hb : ∀ j∈q, j≤chainLen c) (hc : q.IsChain unitStep) :
    (q.map (chainVertex c)).IsChain armUnitAdj :=
  unit_map_chain c armUnitAdj
    (by intro u v h; obtain ⟨i,hi⟩ := h; exact ⟨c,i,harm,hi⟩) q hb hc

def IsArmVertex (v : ExpandedVertex) : Prop :=
  ∃ c : ChainIndex, 26≤c.val ∧ ∃ k : Nat, ∃ hk : k<interiorCount c,
    v=Sum.inr (interiorID c k hk)

theorem arm_edge_has_vertex (u v : ExpandedVertex) (h : armUnitAdj u v) :
    IsArmVertex u ∨ IsArmVertex v := by
  obtain ⟨c,j,hc,hj,hpair⟩ := h
  have hcount := chain_arm_interior c (by omega)
  have hk : j<interiorCount c := by omega
  have hi := chainVertex_interior c j hk
  rcases hpair with h|h
  · exact Or.inr ⟨c,hc,j,hk,h.2.trans hi⟩
  · exact Or.inl ⟨c,hc,j,hk,h.1.trans hi⟩

/-- If no vertex is an arm tag, every edge of the actual path is a core
    unit edge. This does not rely on a bound for the core projection. -/
theorem no_arm_vertex_chain : ∀ p : List ExpandedVertex,
    (∀ v∈p, ¬IsArmVertex v) → p.IsChain expandedAdj → p.IsChain coreUnitAdj
  | [], _, _ => List.isChain_nil
  | [v], _, _ => List.isChain_singleton _
  | u::v::p, hn, hc => by
    obtain ⟨h,ht⟩ := List.isChain_cons_cons.mp hc
    have he : coreUnitAdj u v := by
      rcases (expanded_adj_cases u v).mp h with h|h
      · exact h
      · rcases arm_edge_has_vertex u v h with ha|ha
        · exact False.elim (hn u (by simp) ha)
        · exact False.elim (hn v (by simp) ha)
    exact List.isChain_cons_cons.mpr
      ⟨he,no_arm_vertex_chain (v::p) (fun w hw => hn w (List.mem_cons_of_mem _ hw)) ht⟩

theorem no_arm_vertex_short (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) (ha : ∀ v∈p, ¬IsArmVertex v) :
    goodLength (projectCore p) (p.length-1) :=
  concrete_no_arm_short p hn (no_arm_vertex_chain p ha hc)

end OPL181
