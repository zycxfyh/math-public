import OPL181ExpandedCoreGap

namespace OPL181

theorem project_append {I : Type*} (p q : List (Vertex ⊕ I)) :
    projectCore (p++q) = projectCore p++projectCore q := by
  simp [projectCore]

theorem core_gap_project (a b : Vertex) (m : List ExpandedVertex)
    (hm : projectCore m=[]) :
    projectCore (Sum.inl a::(m++[Sum.inl b])) = [a,b] := by
  rw [project_cons_core,project_append,hm] <;> rfl

/-- A simple actual path from a core to a core has edge count equal to
    pathWeight of its entire core projection. This inductively telescopes
    all full consecutive-core gaps, not a sum over guessed chain labels. -/
theorem core_span_weight_aux (N : Nat) :
    ∀ (a b : Vertex) (m : List ExpandedVertex), m.length≤N →
      (Sum.inl a::(m++[Sum.inl b])).Nodup →
      (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj →
      m.length+1 = pathWeight (projectCore (Sum.inl a::(m++[Sum.inl b]))) := by
  induction N with
  | zero =>
    intro a b m hlen hn hc
    have hm : m=[] := List.length_eq_zero_iff.mp (by omega)
    subst m
    have h := core_direct_weight a b (List.isChain_cons_cons.mp hc).1
    simpa [projectCore,coreTag,pathWeight] using h.2.symm
  | succ N ih =>
    intro a b m hlen hn hc
    cases hm : projectCore m with
    | nil =>
      have hnone : ∀ w∈m, coreTag w=none :=
        List.filterMap_eq_nil_iff.mp hm
      have h := full_core_gap a b m hnone hn hc
      rw [core_gap_project a b m hm]
      simpa [pathWeight] using h.2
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
      have h1 := (full_core_gap a c pre hpre hn1 hc1).2
      have hmlen : m.length=pre.length+post.length+1 := by
        rw [he]
        simp only [List.length_append,List.length_cons]
        omega
      have h2 := ih c b post (by omega) hn2 hc2
      have hp : projectCore (Sum.inl a::(m++[Sum.inl b])) =
          a::projectCore (Sum.inl c::(post++[Sum.inl b])) := by
        have hpre' : projectCore pre=[] := List.filterMap_eq_nil_iff.mpr hpre
        calc
          projectCore (Sum.inl a::(m++[Sum.inl b])) =
              projectCore (Sum.inl a::pre)++
                projectCore (Sum.inl c::(post++[Sum.inl b])) := by
            rw [hp2,project_append]
          _ = a::projectCore (Sum.inl c::(post++[Sum.inl b])) := by
            rw [project_cons_core,hpre'] <;> rfl
      have hw : pathWeight (projectCore (Sum.inl a::(m++[Sum.inl b]))) =
          edgeWeight a c+pathWeight (projectCore (Sum.inl c::(post++[Sum.inl b]))) := by
        rw [hp]
        simp only [project_cons_core,pathWeight]
      omega

theorem core_span_weight (a b : Vertex) (m : List ExpandedVertex)
    (hn : (Sum.inl a::(m++[Sum.inl b])).Nodup)
    (hc : (Sum.inl a::(m++[Sum.inl b])).IsChain expandedAdj) :
    m.length+1 = pathWeight (projectCore (Sum.inl a::(m++[Sum.inl b]))) :=
  core_span_weight_aux m.length a b m (Nat.le_refl _) hn hc

end OPL181
