import OPL181ExpandedChainOwner

namespace OPL181

/-- A noncore tail is empty, a proper initial segment of one full core
    chain, or an initial segment of one terminal arm. Both full edge
    class and exact fixed chain adjacency are retained for later gluing
    and no-return. -/
inductive CoreTail (a : Vertex) (r : List ExpandedVertex) : Prop
  | empty (he : r=[])
  | proper (c : ChainIndex) (z : Vertex) (hne : r≠[])
      (hcore : c.val<26) (hz : z∈neighbors a) (hconn : ChainConnects c a z)
      (hlen : r.length<edgeWeight a z)
      (hsteps : (Sum.inl a::r).IsChain coreUnitAdj)
      (hfixed : (Sum.inl a::r).IsChain (FixedChainAdj c))
  | armTail (c : ChainIndex) (hne : r≠[])
      (harm : 26≤c.val) (hfirst : (chainSpec c).first=a)
      (hterm : a∈terminals) (hlen : r.length≤arm a)
      (hsteps : (Sum.inl a::r).IsChain armUnitAdj)
      (hfixed : (Sum.inl a::r).IsChain (FixedChainAdj c))

theorem actual_core_tail (a : Vertex) (r : List ExpandedVertex)
    (hno : NoCore r) (hn : (Sum.inl a::r).Nodup)
    (hc : (Sum.inl a::r).IsChain expandedAdj) : CoreTail a r := by
  cases hr : r.reverse with
  | nil =>
    have he : r=[] := by simpa using congrArg List.reverse hr
    exact CoreTail.empty he
  | cons w mR =>
    have he : r=mR.reverse++[w] := by simpa using congrArg List.reverse hr
    have hne : r≠[] := by
      intro h
      rw [h] at hr
      simp at hr
    have hw : coreTag w=none := hno w (by rw [he]; simp)
    obtain ⟨v,hv⟩ := (expanded_tag_none w).mp hw
    subst w
    have hm : NoCore mR.reverse := by
      intro u hu
      exact hno u (by rw [he]; exact List.mem_append.mpr (Or.inl hu))
    have hn' : (Sum.inl a::(mR.reverse++[Sum.inr v])).Nodup := by rw [← he]; exact hn
    have hc' : (Sum.inl a::(mR.reverse++[Sum.inr v])).IsChain expandedAdj := by
      rw [← he]
      exact hc
    obtain ⟨c,⟨k,hk,hi⟩,hcase⟩ := core_partial_or_arm_steps a mR.reverse v hm hn' hc'
    obtain ⟨d,j,q,t,_,htv,hmap,hbound,hchain⟩ :=
      core_to_endpoint_coords a mR.reverse (Sum.inr v) hm (Or.inr rfl) hc'
    obtain ⟨l,hl,_,hj⟩ := chainVertex_interior_cases d t v htv
    have hd : d=c := (interiorID_unique d c l k hl hk (hj.trans hi.symm)).1
    subst d
    have hfixed := unit_map_chain c (FixedChainAdj c) (fun _ _ h => h)
      (j::(q++[t])) hbound hchain
    rw [hmap,← he] at hfixed
    have hlen : r.length=mR.reverse.length+1 := by
      rw [he]
      simp
    rcases hcase with ⟨hcore,hsteps,z,hz,hconn,hbound⟩|
        ⟨harm,hsteps,hfirst,_,hterm,hbound⟩
    · exact CoreTail.proper c z hne hcore hz hconn (by omega)
        (by rw [he]; exact hsteps) hfixed
    · exact CoreTail.armTail c hne harm hfirst hterm (by omega)
        (by rw [he]; exact hsteps) hfixed

/-- Two nonempty arm tails at the same attachment cannot both occur in
    a simple path, since that arm row is unique. -/
theorem two_arm_tails_same_core_impossible (a : Vertex) (pre post : List ExpandedVertex)
    (c d : ChainIndex) (hc : 26≤c.val) (hd : 26≤d.val)
    (hca : (chainSpec c).first=a) (hda : (chainSpec d).first=a)
    (hp : pre≠[]) (hq : post≠[])
    (h1 : (Sum.inl a::pre).IsChain (FixedChainAdj c))
    (h2 : (Sum.inl a::post).IsChain (FixedChainAdj d))
    (hn : (pre.reverse++(Sum.inl a::post)).Nodup) : False := by
  have he := arm_chain_first_unique c d hc hd (hca.trans hda.symm)
  subst d
  exact same_chain_turn_impossible c a pre post hp hq h1 h2 hn

/-- A proper terminal segment cannot go into the immediately preceding
    full core gap. State this for the segment oriented outward from the
    last core; the preceding gap is given reversed. -/
theorem proper_after_full_gap_ne (a b z : Vertex) (m r : List ExpandedVertex)
    (c : ChainIndex) (hm : NoCore m) (hr : r≠[])
    (hcore : c.val<26) (hconn : ChainConnects c a z)
    (hc : (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj)
    (hn : (Sum.inl a::(m++[Sum.inl b])).Nodup)
    (ht : (Sum.inl a::r).IsChain (FixedChainAdj c))
    (hwhole : ((m++[Sum.inl b]).reverse++(Sum.inl a::r)).Nodup) : z≠b := by
  intro he
  subst z
  obtain ⟨d,hd,hdconn,hdfix⟩ := full_core_gap_owner a b m hm hn hc
  have hcd := chainConnects_unique c d a b hcore hd hconn hdconn
  subst d
  exact same_chain_turn_impossible c a (m++[Sum.inl b]) r (by simp) hr hdfix ht hwhole

end OPL181
