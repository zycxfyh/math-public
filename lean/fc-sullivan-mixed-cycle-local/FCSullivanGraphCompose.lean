/- STATIC, uncompiled. Assemble the independently supplied outer feedback
   arc sets and one actual middle cut. No new SCC representation. -/
import FCSullivanGraphPathLift
namespace FCSullivanGraph
open Finset FCSullivanLocal
variable {V : Type*}

noncomputable def assembledArcs [Fintype V] (G : Digraph V) {L : Nat}
    (c : Fin L → V) (k : Fin L)
    (FA : Finset (levelVertices G c 0 × levelVertices G c 0))
    (FB : Finset (levelVertices G c 2 × levelVertices G c 2)) : Finset (V × V) := by
  classical
  exact insert (c k,c (cyclicNext k))
    (liftArcs (levelVertices G c 0) FA ∪ liftArcs (levelVertices G c 2) FB)

theorem assembled_card_le [Fintype V] (G : Digraph V) {L : Nat}
    (c : Fin L → V) (k : Fin L)
    (FA : Finset (levelVertices G c 0 × levelVertices G c 0))
    (FB : Finset (levelVertices G c 2 × levelVertices G c 2)) :
    (assembledArcs G c k FA FB).card ≤ FA.card+FB.card+1 := by
  classical
  unfold assembledArcs
  have hu := Finset.card_union_le
    (liftArcs (levelVertices G c 0) FA) (liftArcs (levelVertices G c 2) FB)
  rw [lift_arcs_card,lift_arcs_card] at hu
  have hi := Finset.card_insert_le (c k,c (cyclicNext k))
    (liftArcs (levelVertices G c 0) FA ∪ liftArcs (levelVertices G c 2) FB)
  omega

theorem outer_level_impossible [Fintype V] (G : Digraph V) {L : Nat}
    (c : Fin L → V) (k : Nat) (F : Finset (V × V))
    (E : Finset (levelVertices G c k × levelVertices G c k))
    (hsub : liftArcs (levelVertices G c k) E ⊆ F)
    (hacyc : OriginalAcyclic (originalDeleteArcs
      (inducedDigraph G (levelVertices G c k)) E))
    (x : V) (hx : graphLevel G c x=k)
    (hp : Relation.TransGen (fun a b => graphLevel G c a=k ∧ graphLevel G c b=k ∧
      (originalDeleteArcs G F).Adj a b) x x) : False := by
  have hxS := (mem_levelVertices G c k x).2 hx
  have hs : Relation.TransGen (fun a b =>
      a ∈ levelVertices G c k ∧ b ∈ levelVertices G c k ∧
      (originalDeleteArcs G F).Adj a b) x x :=
    Relation.TransGen.mono (fun a b he =>
      ⟨(mem_levelVertices G c k a).2 he.1,
       (mem_levelVertices G c k b).2 he.2.1, he.2.2⟩) x x hp
  exact outer_closed_impossible G _ F E hsub hacyc x hxS hs

/-- The whole retained graph is acyclic once both outer induced graphs
    have been repaired and an actual middle cut is chosen. No cross
    edges are deleted, and no disjointness of deletion sets is needed. -/
theorem compose_outer_repairs [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (FA : Finset (levelVertices G c 0 × levelVertices G c 0))
    (FB : Finset (levelVertices G c 2 × levelVertices G c 2))
    (hA : OriginalAcyclic (originalDeleteArcs
      (inducedDigraph G (levelVertices G c 0)) FA))
    (hB : OriginalAcyclic (originalDeleteArcs
      (inducedDigraph G (levelVertices G c 2)) FB)) :
    ∃ F : Finset (V × V), F.card ≤ FA.card+FB.card+1 ∧
      OriginalAcyclic (originalDeleteArcs G F) := by
  classical
  obtain ⟨k,hk,hmid⟩ := middle_one_cut_acyclic hm hL h c hinj hc hcap
  let F := assembledArcs G c k FA FB
  have hAsub : liftArcs (levelVertices G c 0) FA ⊆ F := by
    intro e he
    change e ∈ assembledArcs G c k FA FB
    unfold assembledArcs
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl he)))
  have hBsub : liftArcs (levelVertices G c 2) FB ⊆ F := by
    intro e he
    change e ∈ assembledArcs G c k FA FB
    unfold assembledArcs
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr he)))
  have hcut : (c k,c (cyclicNext k)) ∈ F := by simp [F,assembledArcs]
  have hmono (a b : V) (he : (originalDeleteArcs G F).Adj a b) :
      graphLevel G c a ≤ graphLevel G c b :=
    graph_level_mono hm hL h c hinj hc hcap a b he.1
  refine ⟨F,assembled_card_le G c k FA FB,?_⟩
  intro x hp
  have hcases : graphLevel G c x=0 ∨ graphLevel G c x=1 ∨ graphLevel G c x=2 := by
    rcases graph_level_cases G c x with h0|h1|h2|h3
    · exact Or.inr (Or.inl h0.1)
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr h3.1)
  rcases hcases with h0|h1|h2
  · exact outer_level_impossible G c 0 F FA hAsub hA x h0
      (path_at_level _ _ hmono hp 0 h0 h0)
  · have hs := path_at_level _ _ hmono hp 1 h1 h1
    apply hmid x
    refine Relation.TransGen.mono (fun a b he => ?_) x x hs
    refine ⟨he.1,he.2.1,he.2.2.1,?_⟩
    intro heq
    apply he.2.2.2
    rw [heq]
    exact hcut
  · exact outer_level_impossible G c 2 F FB hBsub hB x h2
      (path_at_level _ _ hmono hp 2 h2 h2)

/-- Each outer induced vertex type is genuinely smaller than the
    ambient finite type, since one actual cycle vertex is omitted. -/
theorem outer_level_card_lt [Fintype V] (G : Digraph V) {L : Nat}
    (c : Fin L → V) (i : Fin L) (k : Nat) (hk : k≠1) :
    Fintype.card (levelVertices G c k) < Fintype.card V := by
  classical
  rw [induced_card]
  apply Finset.card_lt_univ_of_notMem (x := c i)
  intro he
  exact hk (((mem_levelVertices G c k (c i)).mp he).symm.trans
    (cycle_level_one G c i))

end FCSullivanGraph
