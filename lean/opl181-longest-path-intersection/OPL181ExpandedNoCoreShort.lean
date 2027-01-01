import OPL181ExpandedChainSteps

namespace OPL181

theorem chainLen_le32 (c : ChainIndex) : chainLen c≤32 := by
  have h : ∀ c∈List.finRange 29, chainLen c≤32 := by decide
  exact h c (List.mem_finRange c)

/-- A path containing only noncore vertices is contiguous in one unique
    chain, even if it traverses an arm. No 192-vertex path enumeration. -/
theorem no_core_path_short (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) (hnone : ∀ w∈p, coreTag w=none) :
    p.length-1≤32 := by
  cases p with
  | nil => simp
  | cons w r =>
    cases hr : r.reverse with
    | nil =>
      have he : r=[] := by simpa using congrArg List.reverse hr
      simp [he]
    | cons v s =>
      have he : r=s.reverse++[v] := by simpa using congrArg List.reverse hr
      rw [he] at hn hc hnone ⊢
      obtain ⟨i,hei⟩ := (expanded_tag_none w).mp (hnone w (by simp))
      obtain ⟨c,k,hk,hec⟩ := interiorID_cover i
      have hw : chainVertex c (k+1)=w := by
        rw [chainVertex_interior c k hk,hec,← hei]
      have hmid : ∀ z∈s.reverse, coreTag z=none := by
        intro z hz
        exact hnone z (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl hz)))
      have hk' : k+1≤chainLen c := by have h:=interior_count_le c; omega
      obtain ⟨q,t,hmap,hbound,hstep,_⟩ := interior_run_coords c s.reverse v (k+1) hk'
        (by rw [hw]; exact hnone w (by simp)) hmid (by rw [hw]; exact hc)
      have hnp : (((k+1)::(q++[t])).map (chainVertex c)).Nodup := by
        rw [hmap,hw]
        exact hn
      have hnc := List.Nodup.of_map (chainVertex c) hnp
      have ht : t≤chainLen c := hbound t (by simp)
      have hlen : q.length=s.reverse.length := by
        have h := congrArg List.length hmap
        simp only [List.length_map,List.length_cons,List.length_append] at h
        omega
      have hmax := chainLen_le32 c
      have hdist := unit_segment_distance (k+1) t q hnc hstep
      simp only [List.length_cons,List.length_append,List.length_nil]
      rcases hdist with h|h <;> omega

theorem no_core_path_good (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) (hnone : ∀ w∈p, coreTag w=none) :
    goodLength (projectCore p) (p.length-1) :=
  projected_length_good (ProjectedLength.short _ _
    (by have h:=no_core_path_short p hn hc hnone; omega))

end OPL181
