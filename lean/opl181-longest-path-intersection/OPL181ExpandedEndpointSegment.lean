import OPL181ExpandedCoreGap

namespace OPL181

/-- A segment with initial core a and all subsequent vertices interior:
    either a proper core-chain segment (strictly below its full weight),
    or a segment in the arm attached at a. Return the unique interior
    owner of the final vertex as well, for later whole-path decomposition. -/
theorem core_partial_or_arm (a : Vertex) (m : List ExpandedVertex) (v : Fin 174)
    (hm : ∀ w∈m, coreTag w=none)
    (hn : (Sum.inl a::(m++[Sum.inr v])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inr v])).IsChain expandedAdj) :
    ∃ c : ChainIndex,
      (∃ k : Nat, ∃ hk : k<interiorCount c, interiorID c k hk=v) ∧
      ((c.val<26 ∧ ∃ z : Vertex, z∈neighbors a ∧
        (((chainSpec c).first=a ∧ (chainSpec c).last=some z) ∨
        ((chainSpec c).first=z ∧ (chainSpec c).last=some a)) ∧
        m.length+1<edgeWeight a z) ∨
      (26≤c.val ∧ (chainSpec c).first=a ∧ (chainSpec c).last=none ∧
        a∈terminals ∧ m.length+1≤arm a)) := by
  obtain ⟨c,j,q,t,hja,htv,hmap,hbound,hchain⟩ :=
    core_to_endpoint_coords a m (Sum.inr v) hm (Or.inr rfl) hc
  obtain ⟨k,hk,hte,he⟩ := chainVertex_interior_cases c t v htv
  have hnmap : ((j::(q++[t])).map (chainVertex c)).Nodup := by
    rw [hmap]
    exact hn
  have hnq := List.Nodup.of_map (chainVertex c) hnmap
  have hj : j≤chainLen c := hbound j (by simp)
  have ht : t≤chainLen c := hbound t (by simp)
  have hlen : q.length=m.length := by
    have h := congrArg List.length hmap
    simp only [List.length_map,List.length_cons,List.length_append,List.length_singleton] at h
    omega
  refine ⟨c,⟨k,hk,he⟩,?_⟩
  by_cases hcore : c.val<26
  · have hcount := chain_core_interior c hcore
    have ht0 : 0<t := by omega
    have htL : t<chainLen c := by omega
    rcases chainVertex_core_cases c j a hj hja with ⟨hj0,hfirst⟩|⟨hjL,hlast⟩
    · let z : Vertex := (coreRow ⟨c.val,hcore⟩).right
      have hlast : (chainSpec c).last=some z := by simp [z,chain_core_spec c hcore]
      have hf := coreChain_facts c hcore a z hfirst hlast
      have hproper := unit_proper_chain (chainLen c) j t q (Or.inl hj0) ht0 htL hnq hchain
      have hw := hf.2.2.2.1
      exact Or.inl ⟨hcore,z,hf.2.1,Or.inl ⟨hfirst,hlast⟩,by omega⟩
    · let z : Vertex := (chainSpec c).first
      have hf := coreChain_facts c hcore z a rfl hlast
      have hproper := unit_proper_chain (chainLen c) j t q (Or.inr hjL) ht0 htL hnq hchain
      have hw := hf.2.2.2.2
      exact Or.inl ⟨hcore,z,hf.2.2.1,Or.inr ⟨rfl,hlast⟩,by omega⟩
  · let u := terminalAt ⟨c.val-26,by have hc:=c.isLt; omega⟩
    have hs : chainSpec c=⟨u,none,arm u⟩ := chain_arm_spec c hcore
    have hlast : (chainSpec c).last=none := by rw [hs]
    rcases chainVertex_core_cases c j a hj hja with ⟨hj0,hfirst⟩|⟨hjL,hlast'⟩
    · have hu : u=a := by simpa [hs] using hfirst
      have hterm0 : u∈terminals := (terminalAt_facts ⟨c.val-26,by have hc:=c.isLt; omega⟩).1
      have hterm : a∈terminals := hu ▸ hterm0
      have hw : chainLen c=arm a := by simp [chainLen,hs,hu]
      have hseg := unit_segment_distance j t q hnq hchain
      rcases hseg with h|h
      · exact Or.inr ⟨by omega,hfirst,hlast,hterm,by omega⟩
      · omega
    · rw [hlast] at hlast'
      contradiction

end OPL181
