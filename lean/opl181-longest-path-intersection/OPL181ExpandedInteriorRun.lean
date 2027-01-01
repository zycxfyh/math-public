import OPL181ExpandedConcreteAdj
import OPL181ExpandedUnitSegment
import OPL181ExpandedProjection

namespace OPL181

theorem expanded_tag_none (v : ExpandedVertex) :
    coreTag v=none ↔ ∃ i : Fin 174, v=Sum.inr i := by
  cases v <;> simp [coreTag]

/-- An edge incident to a currently interior coordinate can only be a unit
    step in its unique chain. This uses actual adjacency, not a supplied
    hypothetical chain membership. -/
theorem interior_adj_coordinate (c : ChainIndex) (j : Nat) (v : ExpandedVertex)
    (hi : coreTag (chainVertex c j)=none)
    (h : expandedAdj (chainVertex c j) v) :
    ∃ k : Nat, k≤chainLen c ∧ chainVertex c k=v ∧ unitStep j k := by
  obtain ⟨i,hei⟩ := (expanded_tag_none _).mp hi
  obtain ⟨l,hl,hj,he⟩ := chainVertex_interior_cases c j i hei
  have hm : chainVertex c j=Sum.inr (interiorID c l hl) := by
    rw [he]
    exact hei
  rw [hm] at h
  rcases (interior_adj_iff c l hl v).mp h with h|⟨hh,h⟩
  · have hc := interior_count_le c
    exact ⟨l,by omega,h.symm,Or.inr (by omega)⟩
  · exact ⟨l+2,by omega,h.symm,Or.inl (by omega)⟩

theorem unitStep_symm {a b : Nat} (h : unitStep a b) : unitStep b a := by
  rcases h with h|h
  · exact Or.inr h
  · exact Or.inl h

/-- Lift an actual contiguous list from an interior starting position
    through a list of interior vertices to an arbitrary last vertex.
    All coordinates remain in the unique initial chain. -/
theorem interior_run_coords (c : ChainIndex) (m : List ExpandedVertex)
    (v : ExpandedVertex) :
    ∀ j : Nat, j≤chainLen c → coreTag (chainVertex c j)=none →
      (∀ w ∈ m, coreTag w=none) →
      (chainVertex c j::(m++[v])).IsChain expandedAdj →
      ∃ q : List Nat, ∃ t : Nat,
        (j::(q++[t])).map (chainVertex c)=chainVertex c j::(m++[v]) ∧
        (∀ z∈j::(q++[t]), z≤chainLen c) ∧
        (j::(q++[t])).IsChain unitStep ∧ chainVertex c t=v := by
  induction m with
  | nil =>
    intro j hj hstart hm hc
    have h : expandedAdj (chainVertex c j) v := (List.isChain_cons_cons.mp hc).1
    obtain ⟨t,ht,he,hs⟩ := interior_adj_coordinate c j v hstart h
    refine ⟨[],t,?_,?_,?_,he⟩
    · simp [he]
    · intro z hz
      simp only [List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl|rfl
      · exact hj
      · exact ht
    · exact List.isChain_cons_cons.mpr ⟨hs,List.isChain_singleton t⟩
  | cons w m ih =>
    intro j hj hstart hm hc
    have hc' : (chainVertex c j::w::(m++[v])).IsChain expandedAdj := hc
    obtain ⟨hstep,htail⟩ := List.isChain_cons_cons.mp hc'
    obtain ⟨k,hk,he,hs⟩ := interior_adj_coordinate c j w hstart hstep
    have hkint : coreTag (chainVertex c k)=none := by
      rw [he]
      exact hm w (by simp)
    have htail' : (chainVertex c k::(m++[v])).IsChain expandedAdj := by
      rw [he]
      exact htail
    obtain ⟨q,t,hq,hbound,hchain,ht⟩ := ih k hk hkint
      (fun z hz => hm z (List.mem_cons_of_mem _ hz)) htail'
    refine ⟨k::q,t,?_,?_,?_,ht⟩
    · change chainVertex c j :: (k::(q++[t])).map (chainVertex c) =
        chainVertex c j::w::(m++[v])
      rw [hq,he]
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · simpa [h] using hj
      · exact hbound z h
    · exact List.isChain_cons_cons.mpr ⟨hs,hchain⟩

/-- Starting at a core vertex followed by at least one noncore vertex,
    a contiguous segment with no other core in its middle has coordinates
    in one actual chain. The final vertex may be core or noncore. -/
theorem core_to_endpoint_coords (a : Vertex) (m : List ExpandedVertex) (v : ExpandedVertex)
    (hm : ∀ w∈m, coreTag w=none)
    (hinterior : m≠[] ∨ coreTag v=none)
    (hc : (Sum.inl a::(m++[v])).IsChain expandedAdj) :
    ∃ c : ChainIndex, ∃ j : Nat, ∃ q : List Nat, ∃ t : Nat,
      chainVertex c j=Sum.inl a ∧ chainVertex c t=v ∧
      (j::(q++[t])).map (chainVertex c)=Sum.inl a::(m++[v]) ∧
      (∀ z∈j::(q++[t]), z≤chainLen c) ∧
      (j::(q++[t])).IsChain unitStep := by
  cases m with
  | nil =>
    have hv : coreTag v=none := by
      rcases hinterior with h|h
      · exact False.elim (h rfl)
      · exact h
    obtain ⟨i,hei⟩ := (expanded_tag_none v).mp hv
    obtain ⟨c,k,hk,he⟩ := interiorID_cover i
    have hvc : chainVertex c (k+1)=v := by
      rw [chainVertex_interior c k hk,he,← hei]
    have hstep : expandedAdj (chainVertex c (k+1)) (Sum.inl a) := by
      rw [hvc]
      exact expanded_adj_symm (List.isChain_cons_cons.mp hc).1
    obtain ⟨j,hj,hstart,hs⟩ := interior_adj_coordinate c (k+1) (Sum.inl a)
      (by rw [hvc]; exact hv) hstep
    refine ⟨c,j,[],k+1,hstart,hvc,?_,?_,?_⟩
    · simp [hstart,hvc]
    · intro z hz
      simp only [List.nil_append,List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl|rfl
      · exact hj
      · have hcount := interior_count_le c
        omega
    · exact List.isChain_cons_cons.mpr ⟨unitStep_symm hs,List.isChain_singleton _⟩
  | cons w m =>
    have hw := hm w (by simp)
    obtain ⟨i,hei⟩ := (expanded_tag_none w).mp hw
    obtain ⟨c,k,hk,he⟩ := interiorID_cover i
    have hwc : chainVertex c (k+1)=w := by
      rw [chainVertex_interior c k hk,he,← hei]
    have hc' : (Sum.inl a::w::(m++[v])).IsChain expandedAdj := hc
    obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp hc'
    have hstep : expandedAdj (chainVertex c (k+1)) (Sum.inl a) := by
      rw [hwc]
      exact expanded_adj_symm h1
    obtain ⟨j,hj,hstart,hs⟩ := interior_adj_coordinate c (k+1) (Sum.inl a)
      (by rw [hwc]; exact hw) hstep
    have htail : (chainVertex c (k+1)::(m++[v])).IsChain expandedAdj := by
      rw [hwc]
      exact h2
    have hk' : k+1≤chainLen c := by have h:=interior_count_le c; omega
    obtain ⟨q,t,hq,hbound,hchain,ht⟩ := interior_run_coords c m v (k+1) hk'
      (by rw [hwc]; exact hw) (fun z hz => hm z (List.mem_cons_of_mem _ hz)) htail
    refine ⟨c,j,(k+1)::q,t,hstart,ht,?_,?_,?_⟩
    · change chainVertex c j :: ((k+1)::(q++[t])).map (chainVertex c) =
        Sum.inl a::w::(m++[v])
      rw [hq,hstart,hwc]
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · simpa [h] using hj
      · exact hbound z h
    · exact List.isChain_cons_cons.mpr ⟨unitStep_symm hs,hchain⟩

end OPL181
