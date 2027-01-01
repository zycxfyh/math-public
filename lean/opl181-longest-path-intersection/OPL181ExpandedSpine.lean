import OPL181ExpandedCoreTail

namespace OPL181

/-- A nonempty core spine is either one core point or the entire
    contiguous span from one core to the last core. -/
inductive CoreSpine : Vertex → Vertex → List ExpandedVertex → Prop
  | single (a : Vertex) : CoreSpine a a [Sum.inl a]
  | span (a b : Vertex) (m : List ExpandedVertex) :
      CoreSpine a b (Sum.inl a::(m++[Sum.inl b]))

theorem spine_frame (p : List ExpandedVertex) : NoCore p ∨
    ∃ pre s post : List ExpandedVertex, ∃ a b : Vertex,
      p=pre++s++post ∧ NoCore pre ∧ NoCore post ∧ CoreSpine a b s := by
  cases actual_core_frame p with
  | none h => exact Or.inl h
  | one pre post a he hp hq =>
    exact Or.inr ⟨pre,[Sum.inl a],post,a,a,by simpa [List.append_assoc] using he,
      hp,hq,CoreSpine.single a⟩
  | span pre m post a b he hp hq =>
    exact Or.inr ⟨pre,Sum.inl a::(m++[Sum.inl b]),post,a,b,
      by simpa [List.append_assoc] using he,hp,hq,CoreSpine.span a b m⟩

theorem spine_start {a b : Vertex} {s : List ExpandedVertex} (h : CoreSpine a b s) :
    ∃ r : List ExpandedVertex, s=Sum.inl a::r := by
  cases h
  · exact ⟨[],rfl⟩
  · exact ⟨_,rfl⟩

theorem spine_end {a b : Vertex} {s : List ExpandedVertex} (h : CoreSpine a b s) :
    ∃ r : List ExpandedVertex, s=r++[Sum.inl b] := by
  cases h with
  | single => exact ⟨[],rfl⟩
  | span b m => exact ⟨Sum.inl a::m,rfl⟩

theorem spine_reverse {a b : Vertex} {s : List ExpandedVertex} (h : CoreSpine a b s) :
    CoreSpine b a s.reverse := by
  cases h with
  | single => exact CoreSpine.single a
  | span b m =>
    have he : (Sum.inl a::(m++[Sum.inl b]) : List ExpandedVertex).reverse =
        Sum.inl b::(m.reverse++[Sum.inl a]) := by simp [List.reverse_append,List.append_assoc]
    rw [he]
    exact CoreSpine.span b a m.reverse

theorem spine_projection {a b : Vertex} {s : List ExpandedVertex} (h : CoreSpine a b s) :
    ∃ r : List Vertex, projectCore s=a::r ∧ (a::r).getLastD a=b := by
  cases h with
  | single => exact ⟨[],rfl,rfl⟩
  | span b m =>
    refine ⟨projectCore m++[b],?_,?_⟩
    · rw [project_cons_core,project_append] <;> rfl
    · change ((a::projectCore m)++[b]).getLastD a=b
      exact List.getLastD_concat

theorem spine_weight {a b : Vertex} {s : List ExpandedVertex} (h : CoreSpine a b s)
    (hn : s.Nodup) (hc : s.IsChain expandedAdj) :
    s.length-1=pathWeight (projectCore s) := by
  cases h with
  | single => rfl
  | span b m =>
    have hw := core_span_weight a b m hn hc
    simp only [List.length_cons,List.length_append,List.length_nil]
    omega

theorem spine_core_steps {a b : Vertex} {s : List ExpandedVertex} (h : CoreSpine a b s)
    (hn : s.Nodup) (hc : s.IsChain expandedAdj) :
    s.IsChain coreUnitAdj := by
  cases h with
  | single => exact List.isChain_singleton _
  | span b m => exact core_span_steps a b m hn hc

theorem spine_same_endpoint_single {a b : Vertex} {s : List ExpandedVertex}
    (h : CoreSpine a b s) (hn : s.Nodup) (he : a=b) : s=[Sum.inl a] := by
  cases h with
  | single => rfl
  | span b m =>
    exact False.elim ((List.nodup_cons.mp hn).1 (by simp [he]))

theorem frame_projection (pre s post : List ExpandedVertex) (hp : NoCore pre)
    (hq : NoCore post) : projectCore (pre++s++post)=projectCore s := by
  rw [project_append,project_append,(noCore_iff_project_nil pre).mp hp,
    (noCore_iff_project_nil post).mp hq]
  simp

theorem frame_length (pre s post : List ExpandedVertex) (a b : Vertex)
    (h : CoreSpine a b s) :
    (pre++s++post).length-1=pre.length+(s.length-1)+post.length := by
  obtain ⟨r,hr⟩ := spine_start h
  have hs : 0<s.length := by simp [hr]
  simp only [List.length_append]
  omega

theorem noCore_reverse {p : List ExpandedVertex} (h : NoCore p) :
    NoCore p.reverse := by
  intro v hv
  exact h v (List.mem_reverse.mp hv)

theorem expanded_chain_reverse {p : List ExpandedVertex} (h : p.IsChain expandedAdj) :
    p.reverse.IsChain expandedAdj :=
  List.isChain_reverse.mpr (h.imp (fun a b h => expanded_adj_symm h))

theorem core_unit_symm : Symmetric coreUnitAdj := by
  intro u v h
  obtain ⟨c,j,hc,he⟩ := h
  exact ⟨c,j,hc,unit_edge_symm he⟩

theorem core_chain_reverse {p : List ExpandedVertex} (h : p.IsChain coreUnitAdj) :
    p.reverse.IsChain coreUnitAdj :=
  List.isChain_reverse.mpr (h.imp (fun a b h => core_unit_symm h))

/-- Actual contiguous prefix and suffix are oriented outward from the
    core spine, retaining their exact Nodup and adjacency. -/
theorem frame_parts (pre s post : List ExpandedVertex) (a b : Vertex)
    (hs : CoreSpine a b s) (hn : (pre++s++post).Nodup)
    (hc : (pre++s++post).IsChain expandedAdj) :
    s.Nodup ∧ s.IsChain expandedAdj ∧
    (Sum.inl a::pre.reverse).Nodup ∧ (Sum.inl a::pre.reverse).IsChain expandedAdj ∧
    (Sum.inl b::post).Nodup ∧ (Sum.inl b::post).IsChain expandedAdj := by
  have hsN := hn.of_append_left.of_append_right
  have hsC := hc.left_of_append.right_of_append
  obtain ⟨l,hl⟩ := spine_start hs
  have hlN : (pre++[Sum.inl a]).Nodup := by
    have h := hn.of_append_left
    rw [hl] at h
    have h' : (pre++[Sum.inl a]++l).Nodup := by simpa [List.append_assoc] using h
    exact h'.of_append_left
  have hlC : (pre++[Sum.inl a]).IsChain expandedAdj := by
    have h := hc.left_of_append
    rw [hl] at h
    have h' : (pre++[Sum.inl a]++l).IsChain expandedAdj := by simpa [List.append_assoc] using h
    exact h'.left_of_append
  have hlRN : (Sum.inl a::pre.reverse).Nodup := by
    simpa using (List.nodup_reverse.mpr hlN)
  have hlRC : (Sum.inl a::pre.reverse).IsChain expandedAdj := by
    simpa using expanded_chain_reverse hlC
  obtain ⟨r,hr⟩ := spine_end hs
  have hrN : (Sum.inl b::post).Nodup := by
    have h : (pre++(s++post)).Nodup := by simpa [List.append_assoc] using hn
    have h' := h.of_append_right
    rw [hr,List.append_assoc] at h'
    exact h'.of_append_right
  have hrC : (Sum.inl b::post).IsChain expandedAdj := by
    have h : (pre++(s++post)).IsChain expandedAdj := by simpa [List.append_assoc] using hc
    have h' := h.right_of_append
    rw [hr,List.append_assoc] at h'
    exact h'.right_of_append
  exact ⟨hsN,hsC,hlRN,hlRC,hrN,hrC⟩

end OPL181
