import OPL181ExpandedOrientedFrame
import OPL181ExpandedNoCoreShort

namespace OPL181

/-- Every actual simple adjacency list in the concrete expanded graph
    has at most 138 edges, and any list of that edge length misses at
    most one of the six native core marks. This is the missing concrete
    to weighted-path semantic arrow, not an enumeration of expanded
    paths. -/
theorem concrete_path_good (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) : goodLength (projectCore p) (p.length-1) := by
  rcases spine_frame p with hnone|⟨pre,s,post,a,b,he,hpre,hpost,hsp⟩
  · exact no_core_path_good p hn hc hnone
  · subst p
    obtain ⟨hsN,hsC,hLN,hLC,hRN,hRC⟩ := frame_parts pre s post a b hsp hn hc
    have hL := actual_core_tail a pre.reverse (noCore_reverse hpre) hLN hLC
    have hR := actual_core_tail b post hpost hRN hRC
    rcases coreTail_class hL with hLc|⟨c,harm,hfirst,hterm,hlen,hne,hfixed⟩
    · rcases coreTail_class hR with hRc|⟨c,harm,hfirst,hterm,hlen,hne,hfixed⟩
      · exact frame_core_only_good pre s post a b hsp hn (spine_core_steps hsp hsN hsC) hLc hRc
      · have heR : (pre++s++post).reverse = post.reverse++s.reverse++pre.reverse := by
          simp [List.reverse_append,List.append_assoc]
        have hnR : (post.reverse++s.reverse++pre.reverse).Nodup := by
          rw [← heR]
          exact List.nodup_reverse.mpr hn
        have hcR : (post.reverse++s.reverse++pre.reverse).IsChain expandedAdj := by
          rw [← heR]
          exact expanded_chain_reverse hc
        have hlenR : post.reverse.length≤arm b := by simpa using hlen
        have hneR : (post.reverse).reverse≠[] := by simpa using hne
        have hfixedR : (Sum.inl b::(post.reverse).reverse).IsChain (FixedChainAdj c) := by
          simpa using hfixed
        have hGood := frame_left_arm_good post.reverse s.reverse pre.reverse b a
          (spine_reverse hsp) (noCore_reverse hpost) (noCore_reverse hpre) hnR hcR c harm hfirst
          hterm hlenR hneR hfixedR hL
        have hlenEq : (post.reverse++s.reverse++pre.reverse).length=(pre++s++post).length := by
          rw [← heR,List.length_reverse]
        have hGoodR : goodLength (projectCore (pre++s++post).reverse)
            ((pre++s++post).length-1) := by
          rw [heR]
          simpa only [hlenEq] using hGood
        rw [project_reverse] at hGoodR
        exact goodLength_of_reverse _ _ hGoodR
    · have hlen' : pre.length≤arm a := by simpa using hlen
      exact frame_left_arm_good pre s post a b hsp hpre hpost hn hc c harm hfirst
        hterm hlen' hne hfixed hR

theorem concrete_path_upper (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) : p.length-1≤138 :=
  (concrete_path_good p hn hc).1

theorem concrete_path_tie_marks (p : List ExpandedVertex) (hn : p.Nodup)
    (hc : p.IsChain expandedAdj) (hlen : p.length-1=138) :
    (missing (projectCore p)).length≤1 :=
  (concrete_path_good p hn hc).2 hlen

/-- At most five actual paths with 138 edges have a shared literal
    graph vertex, one of the native core marks. A separate lower bound
    by concrete witnesses then identifies these paths as longest. -/
theorem concrete_five_ties_common (ps : List (List ExpandedVertex))
    (hcount : ps.length≤5)
    (hpaths : ∀ p∈ps, p.Nodup ∧ p.IsChain expandedAdj ∧ p.length-1=138) :
    ∃ v∈marks, ∀ p∈ps, Sum.inl v∈p := by
  have hm : ∀ q∈ps.map projectCore, (missing q).length≤1 := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hn,hc,hlen⟩ := hpaths p hp
    exact concrete_path_tie_marks p hn hc hlen
  obtain ⟨v,hv,he⟩ := common_mark_five (ps.map projectCore)
    (by simpa only [List.length_map] using hcount) hm
  refine ⟨v,hv,?_⟩
  intro p hp
  exact (core_mem_project v p).mp
    (he (projectCore p) (List.mem_map.mpr ⟨p,hp,rfl⟩))

end OPL181
