import LovaszFourSevenCycle

/- From actual original matchings/minimality to every premise of the
finite normalized path-family lemma. No graph-specific validity flag
is assumed. Requires only a normalized high-root choice; the global
normalization and edge-count selection are separate proof obligations.
Uncompiled candidate. -/
namespace LovaszMin.FourSevenNormalized
open FourSevenPaths FourSevenFlip FourSevenSemantics FourSevenCycle

def hole (s : Bool) (P : Family) (i : Fin 3) : W := emb (target s P i)
def path (s : Bool) (P : Family) (i : Fin 3) : W→W := pathMate (seed s i) (P.tail i)
def deletions (s : Bool) (P : Family) : Fin 4→Option W :=
  Fin.cases (some root) (fun i => some (hole s P i))
def chosen (s : Bool) (P : Family) : Fin 4→W→W :=
  Fin.cases baseMate (path s P)

private theorem seed_inj_check : ∀ (s : Bool) (i j : Fin 3), seed s i=seed s j → i=j := by decide +kernel
theorem seed_injective (s : Bool) : Function.Injective (seed s) := fun i j => seed_inj_check s i j
private theorem start_inj_check : ∀ (s : Bool) (i j : Fin 3), start s i=start s j → i=j := by decide +kernel
theorem seed_start_distinct (s : Bool) : Function.Injective (start s) := fun i j => start_inj_check s i j

def GoodTails (s : Bool) (P : Family) : Prop :=
  ∀ i, P.tail i∈allTails (start s i)
def TruePaths (g : Graph 7) (s : Bool) (P : Family) : Prop :=
  ∀ i, Matching g (some (hole s P i)) (path s P i)

theorem chosen_matching {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate) (hm : TruePaths g s P) :
    ∀ i, Matching g (deletions s P i) (chosen s P i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hb
  · exact hm j

theorem path_root {s : Bool} {P : Family} (ht : GoodTails s P) (i : Fin 3) :
    path s P i root=emb (seed s i) :=
  (pathShape_of_mem (seed s i) (P.tail i) (ht i)).2.1

theorem extra_mem (s : Bool) (P : Family) (e : Edge) :
    e∈extraEdges s P ↔ ∃ i : Fin 3, e∈pathEdges (start s i) (P.tail i) := by
  simp [extraEdges,indices,List.mem_flatMap]

theorem true_path_evidence {g : Graph 7} {s : Bool} {P : Family}
    (ht : GoodTails s P) (hm : TruePaths g s P) :
    (∀ i, g.adj root (emb (seed s i))=true) ∧
      (∀ e∈extraEdges s P,
        edge e.1 e.2=e ∧ e.1≠e.2 ∧
          g.adj (emb e.1) (emb e.2)=true ∧ baseMate (emb e.1)≠emb e.2) := by
  constructor
  · intro i
    exact (pathMate_adjacencies (ht i) (hm i)).1
  · intro e he
    obtain ⟨i,hi⟩ := (extra_mem _ _ _).mp he
    have he' := pathEdge_sorted hi
    have hadj := (pathMate_adjacencies (ht i) (hm i)).2 e hi
    have hn : e.1≠e.2 := by
      intro h
      have hh := hadj.1
      rw [h,g.loopless] at hh
      contradiction
    exact ⟨he',hn,hadj⟩

/-- Removal of a forced edge fails for its tested hole iff every
matching includes it. Only the needed implication is used here. -/
theorem forced_orientation {g : Graph 7} {r a b : W}
    (h : ¬Perfect (removeEdge g a b) (some r))
    {m : W→W} (hm : Matching g (some r) m) : m a=b := by
  by_contra hno
  have hno' : m b≠a := by
    intro he
    have hi := BasisCatalog.mate_involution hm b
    rw [he] at hi
    exact hno hi
  exact h ⟨m,matching_survives hm hno hno'⟩

/-- Each root edge is forced in its own test. The arbitrary chosen
paths have distinct seed partners, so minimality cannot assign a
root edge to the base test or to another deletion. -/
theorem root_edge_forced {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P) (i : Fin 3)
    (m : W→W) (hM : Matching g (some (hole s P i)) m) :
    m root=emb (seed s i) := by
  have he := (true_path_evidence ht hm).1 i
  obtain ⟨k,hk⟩ := hmin root (emb (seed s i)) he
  revert hk
  refine Fin.cases ?_ (fun j=>?_) k
  · intro hh
    have hbad := forced_orientation hh hb
    rw [baseMate_root] at hbad
    exact False.elim (emb_ne_root _ hbad.symm)
  · intro hh
    have hbad := forced_orientation hh (hm j)
    have heq : emb (seed s j)=emb (seed s i) :=
      (path_root ht j).symm.trans hbad
    have hji : j=i := seed_injective s (emb_injective heq)
    subst j
    exact forced_orientation hh hM

theorem enabled_iff (s : Bool) (P : Family) (j : Fin 3) (t : Tail) :
    enabled s (extraEdges s P) j t=true ↔
      ∀ e∈pathEdges (start s j) t,e∈extraEdges s P := by
  unfold enabled
  rw [List.all_eq_true]
  constructor <;> intro h e he
  · have hh := h e he
    simpa using hh
  · simpa using h e he

theorem enabled_matching {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (j : Fin 3) (t : Tail) (hh : t∈allTails (start s j))
    (he : enabled s (extraEdges s P) j t=true) :
    Matching g (some (endpoint (seed s j) t)) (pathMate (seed s j) t) := by
  have hx := true_path_evidence ht hm
  exact pathMate_matching hb (seed s j) t hh (hx.1 j)
    (fun e h => (hx.2 e ((enabled_iff _ _ _ _).mp he e h)).2.2.1)

theorem enabled_correct_start {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (i j : Fin 3) (t : Tail) (hh : t∈allTails (start s j))
    (he : enabled s (extraEdges s P) j t=true)
    (hf : finish (start s j) t=target s P i) : j=i := by
  have hM := enabled_matching hb ht hm j t hh he
  have hEnd : endpoint (seed s j) t=hole s P i := congrArg emb hf
  rw [hEnd] at hM
  have hr := root_edge_forced hb hmin ht hm i _ hM
  have hc := (pathShape_of_mem (seed s j) t hh).2.1
  exact seed_injective s (emb_injective (hc.symm.trans hr))

theorem correct_starts_bool {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate) (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P) :
    rightStarts s P (extraEdges s P)=true := by
  unfold rightStarts
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro t hT
  by_cases he : enabled s (extraEdges s P) j t=true
  · by_cases hf : finish (start s j) t=target s P i
    · have h := enabled_correct_start hb hmin ht hm i j t hT he hf
      simp [he,hf,h]
    · simp [he,hf]
  · simp [he]

theorem own_start_not_later {a : Vertex} {t : Tail}
    (ht : t∈allTails (mate a)) : mate a∉tailVertices t := by
  cases t with
  | stop => simp [tailVertices]
  | one x =>
    have hx := (allTails_one _ _).mp ht
    intro h
    have h' : mate a=x := by simpa [tailVertices] using h
    exact hx (congrArg pairIndex h'.symm)
  | two x y =>
    have hy := (allTails_two _ _ _).mp ht
    intro h
    have h' : mate a=x ∨ mate a=y := by simpa [tailVertices] using h
    exact h'.elim (fun z=>hy.1 (congrArg pairIndex z.symm))
      (fun z=>hy.2.1 (congrArg pairIndex z.symm))

/-- The finite restriction on paths follows from the prefix-switch
argument applied to true graph matchings. -/
theorem normalized_no_later_start {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate) (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P) (i : Fin 3) :
    noLaterStart s (P.tail i)=true := by
  unfold noLaterStart
  apply List.all_eq_true.mpr
  intro v hv
  apply List.all_eq_true.mpr
  intro j hj
  have hne : v≠start s j := by
    intro he
    have hm' : mate (seed s j)∈tailVertices (P.tail i) := by
      change start s j ∈ tailVertices (P.tail i)
      rwa [←he]
    obtain ⟨q,hq,hf,hsub⟩ :=
      suffix_from_start (seed s i) (seed s j) (P.tail i) (ht i) hm'
    have heq : enabled s (extraEdges s P) j q=true := by
      apply (enabled_iff _ _ _ _).mpr
      intro e he'
      exact (extra_mem _ _ _).mpr ⟨i,hsub e he'⟩
    have hji := enabled_correct_start hb hmin ht hm i j q hq heq hf
    subst j
    exact own_start_not_later (ht i) hm'
  simpa using hne

/-- For a true extra edge minimality picks one original deletion
whose every matching uses it; the base matching never does. Every
enabled path for the selected deletion is a genuine such matching. -/
theorem extra_has_forcing_terminal {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate) (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (e : Edge) (he : e∈extraEdges s P) :
    ∃ i : Fin 3, ∀ j : Fin 3, ∀ t∈allTails (start s j),
      enabled s (extraEdges s P) j t=true →
      finish (start s j) t=target s P i →
      e∈pathEdges (start s j) t := by
  rcases (true_path_evidence ht hm).2 e he with ⟨hsort,hne,ha,hbase⟩
  obtain ⟨k,hk⟩ := hmin (emb e.1) (emb e.2) ha
  revert hk
  refine Fin.cases ?_ (fun i=>?_) k
  · intro hh
    exact False.elim (hbase (forced_orientation hh hb))
  · intro hh
    refine ⟨i,?_⟩
    intro j t hT hE hf
    by_contra hmiss
    have hM := enabled_matching hb ht hm j t hT hE
    have hEnd : endpoint (seed s j) t=hole s P i := congrArg emb hf
    rw [hEnd] at hM
    have hwrong := forced_orientation hh hM
    exact (omitted_extra_not_used hT e hsort hne hbase hmiss).1 hwrong

theorem forced_extra_bool {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate) (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P) :
    forcedExtra s P (extraEdges s P)=true := by
  unfold forcedExtra
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨i,hi⟩ := extra_has_forcing_terminal hb hmin ht hm e he
  apply List.any_eq_true.mpr
  refine ⟨i,by simp [indices],?_⟩
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro t hT
  by_cases he' : enabled s (extraEdges s P) j t=true
  · by_cases hf : finish (start s j) t=target s P i
    · have h := hi j t hT he' hf
      simp [he',hf,h]
    · simp [he',hf]
  · simp [he']

theorem normalized_family_valid {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q→q=baseMate)
    (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (hd : Function.Injective (target s P)) :
    validFamily s P=true := by
  have hnodup := (finRange_nodup 3).map hd
  have hc := correct_starts_bool hb hmin ht hm
  have hf := forced_extra_bool hb hmin ht hm
  have hcy := no_cycles_from_uniqueness hb hunique
    (E:=extraEdges s P) (fun e he=>(true_path_evidence ht hm).2 e he |>.2.2.1)
  simp [validFamily,indices,hnodup,hc,hf,hcy]

/-- All of the finite path check's semantic assumptions are now
derived from original graph predicates on the normalized graph.
This no longer assumes validFamily or any of its four conditions. -/
theorem normalized_extra_bound {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q→q=baseMate)
    (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (hd : Function.Injective (target s P)) :
    (extraEdges s P).length≤2 := by
  have hh (i : Fin 3) : P.tail i∈restrictedTails s i :=
    (restricted_mem_iff _ _ _).mpr ⟨ht i,normalized_no_later_start hb hmin ht hm i⟩
  have h0 : P.t0∈restrictedTails s 0 := by simpa [Family.tail] using hh 0
  have h1 : P.t1∈restrictedTails s 1 := by simpa [Family.tail] using hh 1
  have h2 : P.t2∈restrictedTails s 2 := by simpa [Family.tail] using hh 2
  exact normalized_extra_le_two _ _ h0 h1 h2
    (normalized_family_valid hb hunique hmin ht hm hd)

#print axioms true_path_evidence
#print axioms root_edge_forced
#print axioms enabled_matching
#print axioms normalized_no_later_start
#print axioms extra_has_forcing_terminal
#print axioms normalized_family_valid
#print axioms normalized_extra_bound
end LovaszMin.FourSevenNormalized
