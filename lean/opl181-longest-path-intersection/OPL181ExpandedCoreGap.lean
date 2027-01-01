import OPL181ExpandedInteriorRun
import OPL181ExpandedUnitUniq

namespace OPL181

/-- The direct (empty-middle) core gap is a genuine weight-one core row. -/
theorem core_direct_weight (a b : Vertex)
    (h : expandedAdj (Sum.inl a) (Sum.inl b)) :
    b∈neighbors a ∧ edgeWeight a b=1 := by
  obtain ⟨c,j,hj,hpair⟩ := h
  rcases hpair with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨_,hlen,hc,hf,hl⟩ := chainUnit_both_core c j a b hj ha.symm hb.symm
    have h := coreChain_facts c hc a b hf hl
    exact ⟨h.2.1,h.2.2.2.1.trans hlen⟩
  · obtain ⟨_,hlen,hc,hf,hl⟩ := chainUnit_both_core c j b a hj hb.symm ha.symm
    have h := coreChain_facts c hc b a hf hl
    exact ⟨h.2.2.1,h.2.2.2.2.trans hlen⟩

/-- Consecutive projected core labels in an actual simple path traverse
    a full chain, with exactly the declared edge length. -/
theorem full_core_gap (a b : Vertex) (m : List ExpandedVertex)
    (hm : ∀ w∈m, coreTag w=none)
    (hn : (Sum.inl a::(m++[Sum.inl b])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj) :
    b∈neighbors a ∧ m.length+1=edgeWeight a b := by
  by_cases hnil : m=[]
  · subst m
    have h := core_direct_weight a b (List.isChain_cons_cons.mp hc).1
    exact ⟨h.1,by simpa using h.2.symm⟩
  · obtain ⟨c,j,q,t,hja,htb,hmap,hbound,hchain⟩ :=
      core_to_endpoint_coords a m (Sum.inl b) hm (Or.inl hnil) hc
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
    have hne : a≠b := by
      intro he
      exact (List.nodup_cons.mp hn).1 (by simp [he])
    rcases chainVertex_core_cases c j a hj hja with ⟨hj0,hfirst⟩|⟨hjL,hlast⟩
    · rcases chainVertex_core_cases c t b ht htb with ⟨ht0,hfirst'⟩|⟨htL,hlast'⟩
      · exact False.elim (hne (hfirst.symm.trans hfirst'))
      · have hcore : c.val<26 := by
          by_contra hh
          rw [chain_arm_spec c hh] at hlast'
          contradiction
        have hfull := unit_full_chain (chainLen c) j t q (Or.inl ⟨hj0,htL⟩) hnq hchain
        have hf := coreChain_facts c hcore a b hfirst hlast'
        have hw := hf.2.2.2.1
        exact ⟨hf.2.1,by omega⟩
    · rcases chainVertex_core_cases c t b ht htb with ⟨ht0,hfirst'⟩|⟨htL,hlast'⟩
      · have hcore : c.val<26 := by
          by_contra hh
          rw [chain_arm_spec c hh] at hlast
          contradiction
        have hfull := unit_full_chain (chainLen c) j t q (Or.inr ⟨hjL,ht0⟩) hnq hchain
        have hf := coreChain_facts c hcore b a hfirst' hlast
        have hw := hf.2.2.2.2
        exact ⟨hf.2.2.1,by omega⟩
      · exact False.elim (hne (Option.some.inj (hlast.symm.trans hlast')))

/-- Actual graph geometry discharges the previous supplied GapEdges premise. -/
theorem actual_gap_edges (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) : GapEdges p := by
  intro a b pre middle post he hm
  have hp : p=pre++((Sum.inl a::(middle++[Sum.inl b]))++post) := by
    rw [he]
    simp [List.append_assoc]
  rw [hp] at hn hc
  have hnseg := hn.of_append_right.of_append_left
  have hcseg := hc.right_of_append.left_of_append
  exact (full_core_gap a b middle hm hnseg hcseg).1

theorem actual_project_chain (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) :
    (projectCore p).IsChain (fun a b => b∈neighbors a) :=
  project_chain p (actual_gap_edges p hn hc)

end OPL181
