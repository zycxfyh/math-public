/- Connected strengthening of the standard endpoint path-cover bound.
   Uses only actual optimal path cover, flexible endpoint paths, and
   the previously verified singleton-shore forest theorem. -/
import FCWOW40FlexibleEndpoint
import FCWOW40EndpointForest

namespace FCWOW40ConnectedEndpoints
open SimpleGraph Finset FCWOW40Ambient FCWOW40LocalShore FCWOW40BridgeFiber
open FCWOW40PathCoverMerge FCWOW40EndpointForest FCWOW40FlexibleEndpoint
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem piece_start_mem {S : Finset V} (C : Piece G S) : C.startV∈S :=
  Eq.mp (congrArg (fun T : Finset V => C.startV∈T) C.support_eq.symm)
    (List.mem_toFinset.mpr C.walk.start_mem_support)

theorem piece_end_mem {S : Finset V} (C : Piece G S) : C.endV∈S :=
  Eq.mp (congrArg (fun T : Finset V => C.endV∈T) C.support_eq.symm)
    (List.mem_toFinset.mpr C.walk.end_mem_support)

theorem reverse_same_support {u v : V} (p : G.Walk u v) :
    p.reverse.support.toFinset=p.support.toFinset := by
  ext z
  simp

/-- A chosen block endpoint can be a start of a path through the same block. -/
theorem piece_endpoint_start {S : Finset V} (C : Piece G S)
    {x : V} (hx : x=C.startV ∨ x=C.endV) :
    ∃ y : V, ∃ p : G.Walk x y, p.IsPath ∧ S=p.support.toFinset := by
  rcases hx with h|h
  · subst x
    exact ⟨C.endV,C.walk,C.isPath,C.support_eq⟩
  · subst x
    exact ⟨C.startV,C.walk.reverse,C.isPath.reverse,
      C.support_eq.trans (reverse_same_support C.walk).symm⟩

/-- Every supported vertex of a block with a cycle-closing edge is
    flexible as an endpoint; the equal-endpoint case is a singleton. -/
theorem piece_all_starts {S : Finset V} (C : Piece G S)
    (h : C.startV=C.endV ∨ G.Adj C.startV C.endV)
    {x : V} (hx : x∈S) :
    ∃ y : V, ∃ p : G.Walk x y, p.IsPath ∧ S=p.support.toFinset := by
  rcases h with he|ha
  · rcases C with ⟨a,b,p,hp,hs⟩
    change a=b at he
    subst b
    have hn := Walk.isPath_iff_nil.mp hp
    have hxs : x∈p.support := List.mem_toFinset.mp (hs ▸ hx)
    rw [Walk.nil_iff_support_eq.mp hn] at hxs
    have hxa : x=a := by simpa using hxs
    subst x
    exact ⟨a,p,hp,hs⟩
  · have hxs : x∈C.walk.support := List.mem_toFinset.mp (C.support_eq ▸ hx)
    obtain ⟨y,q,hq,hs⟩ := path_start_flexible_of_adjacent C.walk C.isPath ha hxs
    exact ⟨y,q,hq,C.support_eq.trans hs.symm⟩

/-- No orientation of chosen endpoints of two distinct minimum-cover
    blocks has a joining adjacency. -/
theorem minimum_piece_endpoints_nonadjacent {P : Finset (Finset V)}
    (hP : IsPathCoverLiteral G P) (hcard : P.card=pathCoverNumber G)
    {A B : Finset V} (hA : A∈P) (hB : B∈P) (hne : A≠B)
    (C : Piece G A) (D : Piece G B) {x y : V}
    (hx : x=C.startV ∨ x=C.endV) (hy : y=D.startV ∨ y=D.endV) :
    ¬ G.Adj x y := by
  obtain ⟨u,p,hp,hs⟩ := piece_endpoint_start C hx
  obtain ⟨v,q,hq,ht⟩ := piece_endpoint_start D hy
  exact minimum_cross_endpoint hP hcard hA hB hne p.reverse q
    hp.reverse hq (hs.trans (reverse_same_support p).symm) ht

/-- A connected graph with at least two minimum-cover blocks must
    have a chosen nontrivial path whose endpoints are not adjacent. -/
theorem connected_cover_has_separate_endpoints {P : Finset (Finset V)}
    (hG : G.Connected) (hP : IsPathCoverLiteral G P)
    (hcard : P.card=pathCoverNumber G) (h2 : 2≤P.card)
    (C : ∀ i : P, Piece G i.val) :
    ∃ i : P, (C i).startV≠(C i).endV ∧ ¬G.Adj (C i).startV (C i).endV := by
  classical
  by_contra hn
  have hall : ∀ i : P, (C i).startV=(C i).endV ∨ G.Adj (C i).startV (C i).endV := by
    intro i
    by_cases he : (C i).startV=(C i).endV
    · exact Or.inl he
    · exact Or.inr (Classical.byContradiction fun ha => hn ⟨i,he,ha⟩)
  obtain ⟨A,hA,B,hB,hAB⟩ := Finset.one_lt_card.mp (show 1<P.card by omega)
  let i : P := ⟨A,hA⟩
  let j : P := ⟨B,hB⟩
  have hu : (C i).startV∈A := piece_start_mem (C i)
  have hv : (C j).startV∈B := piece_start_mem (C j)
  have hvnot : (C j).startV∉A := fun h =>
    (Finset.disjoint_left.mp (hP.1 A hA B hB hAB)) h hv
  obtain ⟨p⟩ := hG (C i).startV (C j).startV
  obtain ⟨d,_,ha,hna⟩ := p.exists_boundary_dart (A : Set V) hu hvnot
  change d.fst∈A at ha
  change d.snd∉A at hna
  obtain ⟨D,hD,hd⟩ := mem_biUnion.mp (hP.2.1 (mem_univ d.snd))
  have hAD : A≠D := fun h => hna (h.symm ▸ hd)
  let k : P := ⟨D,hD⟩
  obtain ⟨a,r,hr,hrs⟩ := piece_all_starts (C i) (hall i) ha
  obtain ⟨b,s,hs,hss⟩ := piece_all_starts (C k) (hall k) hd
  exact (minimum_cross_endpoint hP hcard hA hD hAD r.reverse s
    hr.reverse hs (hrs.trans (reverse_same_support r).symm) hss) d.adj


end FCWOW40ConnectedEndpoints
