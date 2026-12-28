import LovaszFourSevenFlip

/- Conditional normalized path semantics.  All graph variables are
arbitrary; closed finite checks concern only a fixed three-pair
involution and a legitimate alternating tail, never a graph census.
The prior path check is NOT used to establish these soundness lemmas.
Uncompiled candidate: exact Lean qualification remains required. -/
namespace LovaszMin.FourSevenSemantics
open FourSevenPaths FourSevenFlip
open Classical

def Support (a : Vertex) (t : Tail) (u v : W) : Prop :=
  (u=root ∧ v=emb a) ∨ (v=root ∧ u=emb a) ∨
  (u≠root ∧ v≠root ∧
    (baseMate u=v ∨ edge (lower u) (lower v) ∈ pathEdges (mate a) t))

instance (a : Vertex) (t : Tail) (u v : W) : Decidable (Support a t u v) := by
  unfold Support
  infer_instance

/-- Structural invariant for a local path flip. Besides the involution
and its one fixed endpoint, every resulting pair is in the original
base matching or in exactly the explicit path. Conversely each listed
extra edge occurs in the flip, and is not a base pair. -/
def PathShape (a : Vertex) (t : Tail) : Prop :=
  pathMate a t (endpoint a t) = endpoint a t ∧
  pathMate a t root = emb a ∧
  (∀ u : W, u ≠ endpoint a t →
    pathMate a t u ≠ endpoint a t ∧ pathMate a t (pathMate a t u)=u ∧
      pathMate a t u ≠ u ∧ Support a t u (pathMate a t u)) ∧
  (∀ u v : Vertex, edge u v ∈ pathEdges (mate a) t →
    pathMate a t (emb u) = emb v ∧ baseMate (emb u) ≠ emb v ∧ u≠v)

instance (a : Vertex) (t : Tail) : Decidable (PathShape a t) := by
  unfold PathShape
  infer_instance

private theorem shape_stop : ∀ a : Vertex, PathShape a .stop := by decide +kernel
set_option maxHeartbeats 1500000 in
private theorem shape_one : ∀ a x : Vertex, pairIndex x ≠ pairIndex (mate a) →
    PathShape a (.one x) := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem shape_two : ∀ a x y : Vertex,
    pairIndex x ≠ pairIndex (mate a) ∧ pairIndex y ≠ pairIndex (mate a) ∧
      pairIndex y ≠ pairIndex x → PathShape a (.two x y) := by decide +kernel

theorem pathShape_of_mem (a : Vertex) (t : Tail)
    (ht : t∈allTails (mate a)) : PathShape a t := by
  cases t with
  | stop => exact shape_stop a
  | one x => exact shape_one a x ((allTails_one _ _).mp ht)
  | two x y => exact shape_two a x y ((allTails_two _ _ _).mp ht)

theorem adj_edge_normalize (g : Graph 7) (u v : Vertex)
    (h : g.adj (emb (edge u v).1) (emb (edge u v).2) = true) :
    g.adj (emb u) (emb v) = true := by
  unfold edge at h
  split at h
  · exact h
  · rw [g.symm]
    exact h

private theorem edge_sorted : ∀ u v : Vertex, edge (edge u v).1 (edge u v).2=edge u v := by decide +kernel
theorem normalize_pair (e : Edge) (he : ∃ u v, e=edge u v) :
    edge e.1 e.2=e := by
  obtain ⟨u,v,rfl⟩ := he
  exact edge_sorted u v

theorem pathEdge_sorted {s : Vertex} {t : Tail} {e : Edge}
    (he : e∈pathEdges s t) : edge e.1 e.2 = e := by
  apply normalize_pair e
  cases t with
  | stop => simp [pathEdges] at he
  | one x =>
    have h : e=edge s (mate x) := by simpa [pathEdges] using he
    exact ⟨s,mate x,h⟩
  | two x y =>
    have h : e=edge s (mate x) ∨ e=edge x (mate y) := by simpa [pathEdges] using he
    exact h.elim (fun z => ⟨s,mate x,z⟩) (fun z => ⟨x,mate y,z⟩)

theorem pathMate_matching {g : Graph 7}
    (hb : Matching g (some root) baseMate) (a : Vertex) (t : Tail)
    (ht : t∈allTails (mate a))
    (ha : g.adj root (emb a)=true)
    (he : ∀ e∈pathEdges (mate a) t, g.adj (emb e.1) (emb e.2)=true) :
    Matching g (some (endpoint a t)) (pathMate a t) := by
  have hs := pathShape_of_mem a t ht
  constructor
  · intro u hu
    have h : endpoint a t = u := Option.some.inj hu
    rw [←h]
    exact hs.1
  · intro u hu
    have hne : u ≠ endpoint a t := fun h => hu (congrArg some h.symm)
    rcases hs.2.2.1 u hne with ⟨hret,hinv,hn,hsp⟩
    refine ⟨(fun h => hret (Option.some.inj h).symm),hinv,?_⟩
    rcases hsp with ⟨h0,hv⟩|⟨h0,hv⟩|⟨h0,hv,hp⟩
    · rw [hv,h0]
      exact ha
    · rw [h0,hv,g.symm]
      exact ha
    · rcases hp with hbase|hpath
      · rw [←hbase]
        exact (hb.2 u (fun h=>h0 (Option.some.inj h).symm)).2.2
      · have h := adj_edge_normalize g _ _ (he _ hpath)
        rwa [emb_lower _ h0,emb_lower _ hv] at h

/-- Actual used edge facts, to transfer the witness to any enabled
alternative path. These are proved from true Matching facts, not
postulated from membership in a candidate graph. -/
theorem pathMate_adjacencies {g : Graph 7} {a : Vertex} {t : Tail}
    (ht : t∈allTails (mate a))
    (hm : Matching g (some (endpoint a t)) (pathMate a t)) :
    g.adj root (emb a)=true ∧
    (∀ e∈pathEdges (mate a) t,
      g.adj (emb e.1) (emb e.2)=true ∧ baseMate (emb e.1)≠emb e.2) := by
  have hs := pathShape_of_mem a t ht
  have hr : some (endpoint a t) ≠ some root :=
    fun h=>emb_ne_root (finish (mate a) t) (Option.some.inj h)
  refine ⟨?_,?_⟩
  · simpa [hs.2.1] using (hm.2 root hr).2.2
  · intro e he
    have hn := pathEdge_sorted he
    have hp := hs.2.2.2 e.1 e.2 (by rwa [hn])
    have hret : some (endpoint a t) ≠ some (emb e.1) := by
      intro h
      have hf := hm.1 _ h
      rw [hp.1] at hf
      exact hp.2.2 ((emb_injective hf).symm)
    exact ⟨by simpa only [hp.1] using (hm.2 _ hret).2.2,hp.2.1⟩

/-- If a real extra edge is absent from a legal path, its matching
does not use either orientation of that edge. This is the precise
fact necessary for applying matching_survives, not an assumed
graph reachability condition. -/
theorem omitted_extra_not_used {a : Vertex} {t : Tail}
    (ht : t∈allTails (mate a)) (e : Edge)
    (hsort : edge e.1 e.2=e) (hne : e.1≠e.2)
    (hb : baseMate (emb e.1)≠emb e.2)
    (he : e ∉ pathEdges (mate a) t) :
    pathMate a t (emb e.1)≠emb e.2 ∧
      pathMate a t (emb e.2)≠emb e.1 := by
  have hs := pathShape_of_mem a t ht
  have hleft : pathMate a t (emb e.1)≠emb e.2 := by
    intro h
    have hret : emb e.1≠endpoint a t := by
      intro hh
      rw [hh,hs.1] at h
      exact hne (emb_injective (hh.trans h))
    have hsp := (hs.2.2.1 _ hret).2.2.2
    rw [h] at hsp
    rcases hsp with ⟨x,_⟩|⟨x,_⟩|⟨_,_,x|x⟩
    · exact emb_ne_root _ x
    · exact emb_ne_root _ x
    · exact hb x
    · exact he (by simpa only [lower_emb,hsort] using x)
  refine ⟨hleft,?_⟩
  intro h
  have hret : emb e.2≠endpoint a t := by
    intro hh
    rw [hh,hs.1] at h
    exact hne (emb_injective (h.symm.trans hh.symm))
  have hi := (hs.2.2.1 _ hret).2.1
  rw [h] at hi
  exact hleft hi

/-- A legal path reaching another seed's initial even cell later
can drop its prefix. This gives a path from the other seed to the
same terminal using a subset of the original path edges. -/
theorem suffix_from_start (a b : Vertex) (t : Tail)
    (ht : t∈allTails (mate a)) (h : mate b∈tailVertices t) :
    ∃ q : Tail, q∈allTails (mate b) ∧
      finish (mate b) q = finish (mate a) t ∧
      (∀ e∈pathEdges (mate b) q, e∈pathEdges (mate a) t) := by
  cases t with
  | stop => simp [tailVertices] at h
  | one x =>
    have hx : mate b=x := by simpa [tailVertices] using h
    exact ⟨.stop,allTails_stop _,by simpa [finish] using hx,by simp [pathEdges]⟩
  | two x y =>
    have hxy := (allTails_two _ _ _).mp ht
    have hp : mate b=x ∨ mate b=y := by simpa [tailVertices] using h
    rcases hp with hx|hy
    · refine ⟨.one y,(allTails_one _ _).mpr (by simpa [hx] using hxy.2.2),rfl,?_⟩
      intro e he
      simp only [pathEdges,List.mem_singleton] at he
      simp [pathEdges,hx,he]
    · exact ⟨.stop,allTails_stop _,by simpa [finish] using hy,by simp [pathEdges]⟩

#print axioms pathShape_of_mem
#print axioms pathMate_matching
#print axioms pathMate_adjacencies
#print axioms omitted_extra_not_used
#print axioms suffix_from_start
end LovaszMin.FourSevenSemantics
