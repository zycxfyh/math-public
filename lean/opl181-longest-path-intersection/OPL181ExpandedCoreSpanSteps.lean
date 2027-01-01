import OPL181ExpandedGapSteps

namespace OPL181

variable {T : Type*}

/-- Glue two chained lists at one shared endpoint, without repeating it. -/
theorem chain_join_at (R : T → T → Prop) (x : T) (q : List T)
    (hq : (x::q).IsChain R) (p : List T) (hp : (p++[x]).IsChain R) :
    (p++(x::q)).IsChain R := by
  have hq' : ([x]++q).IsChain R := hq
  have h := hp.append_overlap hq' (by simp)
  simpa [List.append_assoc] using h

/-- All edges between the first and last core in any simple actual
    core-to-core span are core unit edges, not merely a bounded weight. -/
theorem core_span_steps_aux (N : Nat) :
    ∀ (a b : Vertex) (m : List ExpandedVertex), m.length≤N →
      (Sum.inl a::(m++[Sum.inl b])).Nodup →
      (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj →
      (Sum.inl a::(m++[Sum.inl b])).IsChain coreUnitAdj := by
  induction N with
  | zero =>
    intro a b m hlen hn hc
    have hm : m=[] := List.length_eq_zero_iff.mp (by omega)
    subst m
    exact full_core_gap_steps a b [] (by simp) hn hc
  | succ N ih =>
    intro a b m hlen hn hc
    cases hm : projectCore m with
    | nil =>
      exact full_core_gap_steps a b m (List.filterMap_eq_nil_iff.mp hm) hn hc
    | cons c cs =>
      have hm' : m.filterMap coreTag=c::cs := hm
      obtain ⟨pre,w,post,he,hpre,hw,_⟩ := List.filterMap_eq_cons_iff.mp hm'
      have hw' : w=Sum.inl c := (tag_some_iff w c).mp hw
      subst w
      have hp1 : Sum.inl a::(m++[Sum.inl b]) =
          (Sum.inl a::(pre++[Sum.inl c]))++(post++[Sum.inl b]) := by
        rw [he]
        simp [List.append_assoc]
      have hp2 : Sum.inl a::(m++[Sum.inl b]) =
          (Sum.inl a::pre)++(Sum.inl c::(post++[Sum.inl b])) := by
        rw [he]
        simp [List.append_assoc]
      have hn1 : (Sum.inl a::(pre++[Sum.inl c])).Nodup := by
        rw [hp1] at hn
        exact hn.of_append_left
      have hc1 : (Sum.inl a::(pre++[Sum.inl c])).IsChain expandedAdj := by
        rw [hp1] at hc
        exact hc.left_of_append
      have hn2 : (Sum.inl c::(post++[Sum.inl b])).Nodup := by
        rw [hp2] at hn
        exact hn.of_append_right
      have hc2 : (Sum.inl c::(post++[Sum.inl b])).IsChain expandedAdj := by
        rw [hp2] at hc
        exact hc.right_of_append
      have h1 := full_core_gap_steps a c pre hpre hn1 hc1
      have hmlen : m.length=pre.length+post.length+1 := by
        rw [he]
        simp only [List.length_append,List.length_cons]
        omega
      have h2 := ih c b post (by omega) hn2 hc2
      rw [hp2]
      exact chain_join_at coreUnitAdj (Sum.inl c) (post++[Sum.inl b]) h2
        (Sum.inl a::pre) h1

theorem core_span_steps (a b : Vertex) (m : List ExpandedVertex)
    (hn : (Sum.inl a::(m++[Sum.inl b])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj) :
    (Sum.inl a::(m++[Sum.inl b])).IsChain coreUnitAdj :=
  core_span_steps_aux m.length a b m (Nat.le_refl _) hn hc

end OPL181
