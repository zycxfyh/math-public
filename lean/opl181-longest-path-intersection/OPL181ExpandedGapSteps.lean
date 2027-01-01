import OPL181ExpandedChainSteps

namespace OPL181

/-- A complete core gap in a simple path consists entirely of core unit
    edges. Arms have no second core endpoint. -/
theorem full_core_gap_steps (a b : Vertex) (m : List ExpandedVertex)
    (hm : ∀ w∈m, coreTag w=none)
    (hn : (Sum.inl a::(m++[Sum.inl b])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj) :
    (Sum.inl a::(m++[Sum.inl b])).IsChain coreUnitAdj := by
  by_cases hnil : m=[]
  · subst m
    obtain ⟨c,j,hj,hpair⟩ := (List.isChain_cons_cons.mp hc).1
    have hcore : c.val<26 := by
      rcases hpair with h|h
      · exact (chainUnit_both_core c j a b hj h.1.symm h.2.symm).2.2.1
      · exact (chainUnit_both_core c j b a hj h.2.symm h.1.symm).2.2.1
    exact List.isChain_cons_cons.mpr ⟨⟨c,j,hcore,hj,hpair⟩,List.isChain_singleton _⟩
  · obtain ⟨c,j,q,t,hja,htb,hmap,hbound,hchain⟩ :=
      core_to_endpoint_coords a m (Sum.inl b) hm (Or.inl hnil) hc
    have hj : j≤chainLen c := hbound j (by simp)
    have ht : t≤chainLen c := hbound t (by simp)
    have hcore : c.val<26 := by
      by_contra harm
      have hlast : (chainSpec c).last=none := by rw [chain_arm_spec c harm]
      have ha : (chainSpec c).first=a := by
        rcases chainVertex_core_cases c j a hj hja with h|h
        · exact h.2
        · have he := h.2
          rw [hlast] at he
          contradiction
      have hb : (chainSpec c).first=b := by
        rcases chainVertex_core_cases c t b ht htb with h|h
        · exact h.2
        · have he := h.2
          rw [hlast] at he
          contradiction
      have he : a=b := ha.symm.trans hb
      exact (List.nodup_cons.mp hn).1 (by simp [he])
    have h := unit_map_core c hcore (j::(q++[t])) hbound hchain
    rw [hmap] at h
    exact h

/-- The preceding exact endpoint bound can now also mark the *whole*
    terminal segment as core or arm edges, not only its last tag. -/
theorem core_partial_or_arm_steps (a : Vertex) (m : List ExpandedVertex) (v : Fin 174)
    (hm : ∀ w∈m, coreTag w=none)
    (hn : (Sum.inl a::(m++[Sum.inr v])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inr v])).IsChain expandedAdj) :
    ∃ c : ChainIndex,
      (∃ k : Nat, ∃ hk : k<interiorCount c, interiorID c k hk=v) ∧
      ((c.val<26 ∧ (Sum.inl a::(m++[Sum.inr v])).IsChain coreUnitAdj ∧
        ∃ z : Vertex, z∈neighbors a ∧
        (((chainSpec c).first=a ∧ (chainSpec c).last=some z) ∨
        ((chainSpec c).first=z ∧ (chainSpec c).last=some a)) ∧
        m.length+1<edgeWeight a z) ∨
      (26≤c.val ∧ (Sum.inl a::(m++[Sum.inr v])).IsChain armUnitAdj ∧
        (chainSpec c).first=a ∧ (chainSpec c).last=none ∧
        a∈terminals ∧ m.length+1≤arm a)) := by
  obtain ⟨c,⟨k,hk,hi⟩,hcase⟩ := core_partial_or_arm a m v hm hn hc
  obtain ⟨d,j,q,t,_,htv,hmap,hbound,hchain⟩ :=
    core_to_endpoint_coords a m (Sum.inr v) hm (Or.inr rfl) hc
  obtain ⟨l,hl,_,he⟩ := chainVertex_interior_cases d t v htv
  have hd : d=c := (interiorID_unique d c l k hl hk (he.trans hi.symm)).1
  subst d
  refine ⟨c,⟨k,hk,hi⟩,?_⟩
  rcases hcase with ⟨hcore,hz⟩|⟨harm,ha⟩
  · have hp := unit_map_core c hcore (j::(q++[t])) hbound hchain
    rw [hmap] at hp
    exact Or.inl ⟨hcore,hp,hz⟩
  · have hp := unit_map_arm c harm (j::(q++[t])) hbound hchain
    rw [hmap] at hp
    exact Or.inr ⟨harm,hp,ha⟩

end OPL181
