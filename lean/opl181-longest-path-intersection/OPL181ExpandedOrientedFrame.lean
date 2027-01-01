import OPL181ExpandedSpinePrevious

namespace OPL181

theorem coreTail_class {a : Vertex} {r : List ExpandedVertex}
    (h : CoreTail a r) :
    (Sum.inl a::r).IsChain coreUnitAdj ∨
    ∃ c : ChainIndex, 26≤c.val ∧ (chainSpec c).first=a ∧
      a∈terminals ∧ r.length≤arm a ∧ r≠[] ∧
      (Sum.inl a::r).IsChain (FixedChainAdj c) := by
  cases h with
  | empty he =>
    subst r
    exact Or.inl (List.isChain_singleton _)
  | proper c z hne hcore hz hconn hlen hsteps hfixed =>
    exact Or.inl hsteps
  | armTail c hne harm hfirst hterm hlen hsteps hfixed =>
    exact Or.inr ⟨c,harm,hfirst,hterm,hlen,hne,hfixed⟩

/-- If both tails are core-only, the entire actual list uses at most
    the 124 core unit edges; the earlier native injective edge trace
    is the sufficient numerical bound. -/
theorem frame_core_only_good (pre s post : List ExpandedVertex) (a b : Vertex)
    (hsp : CoreSpine a b s) (hn : (pre++s++post).Nodup)
    (hs : s.IsChain coreUnitAdj)
    (hpre : (Sum.inl a::pre.reverse).IsChain coreUnitAdj)
    (hpost : (Sum.inl b::post).IsChain coreUnitAdj) :
    goodLength (projectCore (pre++s++post)) ((pre++s++post).length-1) := by
  have hL : (pre++[Sum.inl a]).IsChain coreUnitAdj := by
    simpa [List.reverse_cons] using core_chain_reverse hpre
  obtain ⟨r,hr⟩ := spine_start hsp
  have hLR : (pre++s).IsChain coreUnitAdj := by
    rw [hr] at hs ⊢
    exact chain_join_at coreUnitAdj (Sum.inl a) r hs pre hL
  obtain ⟨q,hq⟩ := spine_end hsp
  have hLlast : ((pre++q)++[Sum.inl b]).IsChain coreUnitAdj := by
    simpa [hq,List.append_assoc] using hLR
  have hjoined := chain_join_at coreUnitAdj (Sum.inl b) post hpost (pre++q) hLlast
  have hwhole : (pre++s++post).IsChain coreUnitAdj := by
    simpa [hq,List.append_assoc] using hjoined
  exact concrete_no_arm_short _ hn hwhole

/-- Actual oriented frame with an arm at the first core. Empty, proper,
    and arm tails at the final core are exactly the native
    ProjectedLength one, oneInterior and two cases. -/
theorem frame_left_arm_good (pre s post : List ExpandedVertex) (a b : Vertex)
    (hsp : CoreSpine a b s) (hp : NoCore pre) (hq : NoCore post)
    (hn : (pre++s++post).Nodup) (hc : (pre++s++post).IsChain expandedAdj)
    (c : ChainIndex) (harm : 26≤c.val) (hfirst : (chainSpec c).first=a)
    (ha : a∈terminals) (hpreLen : pre.length≤arm a) (hpreNe : pre.reverse≠[])
    (hfix : (Sum.inl a::pre.reverse).IsChain (FixedChainAdj c))
    (hpost : CoreTail b post) :
    goodLength (projectCore (pre++s++post)) ((pre++s++post).length-1) := by
  obtain ⟨hsN,hsC,_,_,_,_⟩ := frame_parts pre s post a b hsp hn hc
  obtain ⟨r,hproj,hlast⟩ := spine_projection hsp
  have hPN : (a::r).Nodup := by
    rw [← hproj]
    exact project_nodup s hsN
  have hPC : (a::r).IsChain (fun a b => b∈neighbors a) := by
    rw [← hproj]
    exact actual_project_chain s hsN hsC
  have hw : s.length-1=pathWeight (a::r) := by
    rw [← hproj]
    exact spine_weight hsp hsN hsC
  have hlen : (pre++s++post).length-1=pre.length+pathWeight (a::r)+post.length := by
    rw [frame_length pre s post a b hsp,hw]
  have hprojWhole := (frame_projection pre s post hp hq).trans hproj
  rw [hprojWhole]
  cases hpost with
  | empty he =>
    have hlen' : (pre++s++post).length-1=pre.length+pathWeight (a::r) := by
      simpa [he] using hlen
    exact projected_length_good
      (ProjectedLength.one a r pre.length _ ha hPN hPC hpreLen hlen')
  | proper d z hne hcore hz hconn hpostLen hsteps hfixed =>
    have hTail : (s++post).Nodup := by
      have h : (pre++(s++post)).Nodup := by simpa [List.append_assoc] using hn
      exact h.of_append_right
    have hprev : some z≠(a::r).reverse[1]? := by
      rw [← hproj]
      exact proper_spine_prev_ne hsp hsN hsC d z post hne hcore hconn hfixed hTail
    have hz' : z∈neighbors ((a::r).getLastD a) := by rw [hlast]; exact hz
    have ht : post.length<edgeWeight ((a::r).getLastD a) z := by rw [hlast]; exact hpostLen
    exact projected_length_good
      (ProjectedLength.oneInterior a r pre.length post.length _ z
        ha hPN hPC hpreLen hz' hprev ht hlen)
  | armTail d hne harm' hfirst' hterm hpostLen hsteps hfixed =>
    by_cases hab : a=b
    · cases hab
      have hsEq : s=[Sum.inl a] := spine_same_endpoint_single hsp hsN rfl
      have hno : ((pre.reverse).reverse++(Sum.inl a::post)).Nodup := by
        simpa [hsEq,List.append_assoc] using hn
      exact False.elim (two_arm_tails_same_core_impossible a pre.reverse post c d
        harm harm' hfirst hfirst' hpreNe hne hfix hfixed hno)
    · have hy : (a::r).getLastD a∈terminals := by rw [hlast]; exact hterm
      have hxy : (a::r).getLastD a≠a := by rw [hlast]; exact Ne.symm hab
      have hb : post.length≤arm ((a::r).getLastD a) := by rw [hlast]; exact hpostLen
      exact projected_length_good
        (ProjectedLength.two a r pre.length post.length _ ha hPN hPC hy hxy hpreLen hb hlen)

end OPL181
