import OPL181ExpandedSpine

namespace OPL181

/-- A nonempty proper terminal segment cannot go back along the preceding
    projected edge. Here the index of the previous projected core is
    extracted from the actual full spine, not separately supplied. -/
theorem proper_spine_prev_ne {a b : Vertex} {s : List ExpandedVertex}
    (hsp : CoreSpine a b s) (hn : s.Nodup) (hc : s.IsChain expandedAdj)
    (c : ChainIndex) (z : Vertex) (post : List ExpandedVertex)
    (hr : post≠[]) (hcore : c.val<26) (hconn : ChainConnects c b z)
    (ht : (Sum.inl b::post).IsChain (FixedChainAdj c))
    (hwhole : (s++post).Nodup) :
    some z≠(projectCore s).reverse[1]? := by
  cases hsp with
  | single => simp [projectCore,coreTag]
  | span b m =>
    let l : List ExpandedVertex := Sum.inl a::m
    let q := projectCore l
    have hne : q≠[] := by simp [q,l]
    cases hq : q.reverse with
    | nil =>
      have he : q=[] := by simpa using congrArg List.reverse hq
      exact False.elim (hne he)
    | cons x u =>
      have hp : q=u.reverse++[x] := by simpa using congrArg List.reverse hq
      have hp' : projectCore l=u.reverse++[x] := hp
      obtain ⟨pre,gap,he,_,hgap⟩ := split_last_core l x u.reverse hp'
      have hs : Sum.inl a::(m++[Sum.inl b]) =
          pre++(Sum.inl x::(gap++[Sum.inl b])) := by
        change l++[Sum.inl b]=_
        rw [he]
        simp [List.append_assoc]
      have hN : (Sum.inl x::(gap++[Sum.inl b])).Nodup := by
        rw [hs] at hn
        exact hn.of_append_right
      have hC : (Sum.inl x::(gap++[Sum.inl b])).IsChain expandedAdj := by
        rw [hs] at hc
        exact hc.right_of_append
      have hwhole' : ((Sum.inl x::(gap++[Sum.inl b]))++post).Nodup := by
        rw [hs,List.append_assoc] at hwhole
        exact hwhole.of_append_right
      have hNR : (Sum.inl b::(gap.reverse++[Sum.inl x])).Nodup := by
        simpa [List.reverse_append,List.append_assoc] using List.nodup_reverse.mpr hN
      have hCR : (Sum.inl b::(gap.reverse++[Sum.inl x])).IsChain expandedAdj := by
        simpa [List.reverse_append,List.append_assoc] using expanded_chain_reverse hC
      have hwholeR : ((gap.reverse++[Sum.inl x]).reverse++(Sum.inl b::post)).Nodup := by
        simpa [List.reverse_append,List.reverse_reverse,List.append_assoc] using hwhole'
      have hzx := proper_after_full_gap_ne b x z gap.reverse post c
        (noCore_reverse hgap) hr hcore hconn hCR hNR ht hwholeR
      have hproj : projectCore (Sum.inl a::(m++[Sum.inl b])) =
          (u.reverse++[x])++[b] := by
        change projectCore (l++[Sum.inl b])=_
        rw [project_append,hp'] <;> rfl
      have hx : (projectCore (Sum.inl a::(m++[Sum.inl b]))).reverse[1]?=some x := by
        rw [hproj]
        simp [List.reverse_append]
      intro h
      rw [hx] at h
      exact hzx (Option.some.inj h)

end OPL181
