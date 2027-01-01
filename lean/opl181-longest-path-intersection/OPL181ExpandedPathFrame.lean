import OPL181ExpandedCoreSpanSteps

namespace OPL181

def NoCore (p : List ExpandedVertex) : Prop := ∀ w∈p, coreTag w=none

theorem noCore_iff_project_nil (p : List ExpandedVertex) :
    NoCore p ↔ projectCore p=[] :=
  List.filterMap_eq_nil_iff.symm

/-- Exact first-core decomposition from the native filterMap law. -/
theorem split_first_core (p : List ExpandedVertex) (a : Vertex) (r : List Vertex)
    (h : projectCore p=a::r) :
    ∃ pre post : List ExpandedVertex,
      p=pre++(Sum.inl a::post) ∧ NoCore pre ∧ projectCore post=r := by
  obtain ⟨pre,w,post,he,hpre,hw,hpost⟩ :=
    List.filterMap_eq_cons_iff.mp (show p.filterMap coreTag=a::r from h)
  have hw' : w=Sum.inl a := (tag_some_iff w a).mp hw
  subst w
  exact ⟨pre,post,he,hpre,hpost⟩

/-- Exact last-core decomposition, using the already proved reversal
    of the core projection rather than a second list scanner. -/
theorem split_last_core (p : List ExpandedVertex) (a : Vertex) (r : List Vertex)
    (h : projectCore p=r++[a]) :
    ∃ pre post : List ExpandedVertex,
      p=pre++(Sum.inl a::post) ∧ projectCore pre=r ∧ NoCore post := by
  have hr : projectCore p.reverse=a::r.reverse := by
    rw [project_reverse,h]
    simp
  obtain ⟨postR,preR,he,hpost,hpre⟩ := split_first_core p.reverse a r.reverse hr
  refine ⟨preR.reverse,postR.reverse,?_,?_,?_⟩
  · have hrev := congrArg List.reverse he
    simpa [List.append_assoc] using hrev
  · rw [project_reverse,hpre,List.reverse_reverse]
  · intro w hw
    exact hpost w (List.mem_reverse.mp hw)

/-- Exact path framing: there are no cores, exactly one core with two
    noncore tails, or a complete core-to-core span and two noncore tails. -/
inductive CoreFrame (p : List ExpandedVertex) : Prop
  | none (h : NoCore p)
  | one (pre post : List ExpandedVertex) (a : Vertex)
      (he : p=pre++(Sum.inl a::post)) (hpre : NoCore pre) (hpost : NoCore post)
  | span (pre middle post : List ExpandedVertex) (a b : Vertex)
      (he : p=pre++(Sum.inl a::(middle++(Sum.inl b::post))))
      (hpre : NoCore pre) (hpost : NoCore post)

theorem actual_core_frame (p : List ExpandedVertex) : CoreFrame p := by
  cases hp : projectCore p with
  | nil =>
    exact CoreFrame.none ((noCore_iff_project_nil p).mpr hp)
  | cons a r =>
    obtain ⟨pre,tail,he,hpre,htail⟩ := split_first_core p a r hp
    cases hr : r.reverse with
    | nil =>
      have hn : r=[] := by simpa using congrArg List.reverse hr
      exact CoreFrame.one pre tail a he hpre
        ((noCore_iff_project_nil tail).mpr (htail.trans hn))
    | cons b s =>
      have hs : r=s.reverse++[b] := by simpa using congrArg List.reverse hr
      obtain ⟨middle,post,ht,_,hpost⟩ := split_last_core tail b s.reverse (htail.trans hs)
      exact CoreFrame.span pre middle post a b (by rw [he,ht]) hpre hpost

end OPL181
