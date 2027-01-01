import OPL181ExpandedPathFrame

namespace OPL181

def FixedChainAdj (c : ChainIndex) (u v : ExpandedVertex) : Prop :=
  ∃ j : Nat, UnitEdge c j u v

theorem fixedChainAdj_symm (c : ChainIndex) : Symmetric (FixedChainAdj c) := by
  intro u v h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,unit_edge_symm hj⟩

def ChainConnects (c : ChainIndex) (a b : Vertex) : Prop :=
  ((chainSpec c).first=a ∧ (chainSpec c).last=some b) ∨
  ((chainSpec c).first=b ∧ (chainSpec c).last=some a)

theorem chainConnects_unique (c d : ChainIndex) (a b : Vertex)
    (hc : c.val<26) (hd : d.val<26)
    (h : ChainConnects c a b) (h' : ChainConnects d a b) : c=d := by
  rcases h with h|h <;> rcases h' with h'|h'
  · exact coreChain_endpoints_unique c d hc hd (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)
  · have h1 := (coreChain_facts c hc a b h.1 h.2).1
    have h2 := (coreChain_facts d hd b a h'.1 h'.2).1
    omega
  · have h1 := (coreChain_facts c hc b a h.1 h.2).1
    have h2 := (coreChain_facts d hd a b h'.1 h'.2).1
    omega
  · exact coreChain_endpoints_unique c d hc hd (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

/-- There is only one arm row with a given core attachment. -/
theorem arm_chain_first_unique (c d : ChainIndex) (hc : 26≤c.val)
    (hd : 26≤d.val) (h : (chainSpec c).first=(chainSpec d).first) : c=d := by
  have hinj : ∀ i∈List.finRange 3, ∀ j∈List.finRange 3,
      terminalAt i=terminalAt j → i=j := by decide
  rw [chain_arm_spec c (by omega),chain_arm_spec d (by omega)] at h
  let i : Fin 3 := ⟨c.val-26,by have h:=c.isLt; omega⟩
  let j : Fin 3 := ⟨d.val-26,by have h:=d.isLt; omega⟩
  have he : terminalAt i=terminalAt j := h
  have hij := congrArg (fun z : Fin 3 => z.val) (hinj i (List.mem_finRange i) j (List.mem_finRange j) he)
  change c.val-26=d.val-26 at hij
  exact Fin.ext (by omega)

/-- The unique neighbor *in a specified chain* at a core endpoint. -/
def chainNextAt (c : ChainIndex) (a : Vertex) : ExpandedVertex :=
  if (chainSpec c).first=a then chainVertex c 1
  else chainVertex c (chainLen c-1)

theorem fixed_core_next (c : ChainIndex) (a : Vertex) (v : ExpandedVertex)
    (h : FixedChainAdj c (Sum.inl a) v) : v=chainNextAt c a := by
  obtain ⟨j,hj,hpair⟩ := h
  rcases hpair with h|h
  · rcases chainVertex_core_cases c j a (by omega) h.1.symm with ⟨h0,hf⟩|⟨hl,hlast⟩
    · subst j
      simpa [chainNextAt,hf] using h.2
    · omega
  · rcases chainVertex_core_cases c (j+1) a (by omega) h.1.symm with ⟨h0,hf⟩|⟨hl,hlast⟩
    · omega
    · have hf := chain_end_ne c a hlast
      have hj' : j=chainLen c-1 := by omega
      simpa [chainNextAt,hf,hj'] using h.2

/-- A simple path cannot turn back into a chain already used at the
    same core endpoint: both nonempty halves would share the unique
    first neighbor in that chain. -/
theorem same_chain_turn_impossible (c : ChainIndex) (a : Vertex)
    (r s : List ExpandedVertex) (hr : r≠[]) (hs : s≠[])
    (h1 : (Sum.inl a::r).IsChain (FixedChainAdj c))
    (h2 : (Sum.inl a::s).IsChain (FixedChainAdj c))
    (hn : (r.reverse++(Sum.inl a::s)).Nodup) : False := by
  cases r with
  | nil => exact hr rfl
  | cons u r =>
    cases s with
    | nil => exact hs rfl
    | cons v s =>
      have hu := fixed_core_next c a u (List.isChain_cons_cons.mp h1).1
      have hv := fixed_core_next c a v (List.isChain_cons_cons.mp h2).1
      have hcross := (List.nodup_append.mp hn).2.2
      exact hcross u (by simp) v (by simp) (hu.trans hv.symm)

/-- Identify the exact owner chain of a complete simple core gap.
    Unlike the prior numerical theorem this retains all edge addresses,
    up to the single chain index, for a later no-return argument. -/
theorem full_core_gap_owner (a b : Vertex) (m : List ExpandedVertex)
    (hm : NoCore m) (hn : (Sum.inl a::(m++[Sum.inl b])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj) :
    ∃ c : ChainIndex, c.val<26 ∧ ChainConnects c a b ∧
      (Sum.inl a::(m++[Sum.inl b])).IsChain (FixedChainAdj c) := by
  by_cases hnil : m=[]
  · subst m
    obtain ⟨c,j,hj,hpair⟩ := (List.isChain_cons_cons.mp hc).1
    have hfix : ([Sum.inl a,Sum.inl b]:List ExpandedVertex).IsChain (FixedChainAdj c) :=
      List.isChain_cons_cons.mpr ⟨⟨j,hj,hpair⟩,List.isChain_singleton _⟩
    rcases hpair with h|h
    · obtain ⟨_,_,hh,hfa,hlb⟩ := chainUnit_both_core c j a b hj h.1.symm h.2.symm
      exact ⟨c,hh,Or.inl ⟨hfa,hlb⟩,hfix⟩
    · obtain ⟨_,_,hh,hfb,hla⟩ := chainUnit_both_core c j b a hj h.2.symm h.1.symm
      exact ⟨c,hh,Or.inr ⟨hfb,hla⟩,hfix⟩
  · obtain ⟨c,j,q,t,hja,htb,hmap,hbound,hchain⟩ :=
      core_to_endpoint_coords a m (Sum.inl b) hm (Or.inl hnil) hc
    have hj : j≤chainLen c := hbound j (by simp)
    have ht : t≤chainLen c := hbound t (by simp)
    have hfix := unit_map_chain c (FixedChainAdj c) (fun _ _ h => h)
      (j::(q++[t])) hbound hchain
    rw [hmap] at hfix
    have hne : a≠b := by
      intro he
      exact (List.nodup_cons.mp hn).1 (by simp [he])
    rcases chainVertex_core_cases c j a hj hja with hfa|hla <;>
      rcases chainVertex_core_cases c t b ht htb with hfb|hlb
    · exact False.elim (hne (hfa.2.symm.trans hfb.2))
    · have hh : c.val<26 := by
        by_contra h
        have he := hlb.2
        rw [chain_arm_spec c h] at he
        contradiction
      exact ⟨c,hh,Or.inl ⟨hfa.2,hlb.2⟩,hfix⟩
    · have hh : c.val<26 := by
        by_contra h
        have he := hla.2
        rw [chain_arm_spec c h] at he
        contradiction
      exact ⟨c,hh,Or.inr ⟨hfb.2,hla.2⟩,hfix⟩
    · exact False.elim (hne (Option.some.inj (hla.2.symm.trans hlb.2)))

end OPL181
