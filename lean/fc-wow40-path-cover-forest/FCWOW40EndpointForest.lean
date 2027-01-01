/- Minimum path cover endpoints form an independent set (standard
   undirected Gallai–Milgram bound). The existing k=1 shore lemma turns
   one extra vertex into an actual induced forest. -/
import FCWOW40PathCoverMerge

namespace FCWOW40EndpointForest
open SimpleGraph Finset FCWOW40Ambient FCWOW40LocalShore FCWOW40PathCoverMerge FCWOW40BridgeFiber
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

structure Piece (G : SimpleGraph V) (S : Finset V) where
  startV : V
  endV : V
  walk : G.Walk startV endV
  isPath : walk.IsPath
  support_eq : S=walk.support.toFinset

theorem minimum_starts_independent (G : SimpleGraph V) :
    ∃ I : Finset V, IndependentOn G I ∧ I.card=pathCoverNumber G := by
  classical
  obtain ⟨P,hP,hcard⟩ := minimum_cover_exists G
  have hex : ∀ i : P, Nonempty (Piece G i.val) := by
    intro i
    obtain ⟨a,b,p,hp,hs⟩ := hP.2.2 i.val i.property
    exact ⟨⟨a,b,p,hp,hs⟩⟩
  let C : ∀ i : P, Piece G i.val := fun i => Classical.choice (hex i)
  let a : P→V := fun i => (C i).startV
  have hm : ∀ i, a i∈i.val := by
    intro i
    rw [(C i).support_eq]
    exact List.mem_toFinset.mpr (C i).walk.start_mem_support
  have hinj : Function.Injective a := by
    intro i j h
    by_contra hn
    have hv : i.val≠j.val := fun he => hn (Subtype.ext he)
    have hd := hP.1 i.val i.property j.val j.property hv
    exact (Finset.disjoint_left.mp hd) (hm i) (h.symm ▸ hm j)
  have hsep : ∀ i j : P, i≠j → ¬G.Adj (a i) (a j) := by
    intro i j hn
    have hv : i.val≠j.val := fun he => hn (Subtype.ext he)
    have hrev : i.val=(C i).walk.reverse.support.toFinset := by
      calc
        i.val = (C i).walk.support.toFinset := (C i).support_eq
        _ = (C i).walk.reverse.support.toFinset := by
          rw [Walk.support_reverse]
          ext z
          simp
    exact minimum_cross_endpoint hP hcard i.property j.property hv
      (C i).walk.reverse (C j).walk (C i).isPath.reverse (C j).isPath
      hrev (C j).support_eq
  let I := (univ : Finset P).image a
  have hIcard : I.card=pathCoverNumber G := by
    change ((univ : Finset P).image a).card=pathCoverNumber G
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe,hcard]
  refine ⟨I,?_,hIcard⟩
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  by_cases hn : i=j
  · subst j
    exact hxy.ne rfl
  · exact hsep i j hn hxy

/-- For any finite graph with at least one edge, f≥p+1. This is not
    restricted to cactus or even-hole-free graphs. -/
theorem pathCover_succ_le_forest_of_edge {u v : V} (hadj : G.Adj u v) :
    pathCoverNumber G+1≤forestSize G := by
  obtain ⟨I,hI,hcard⟩ := minimum_starts_independent G
  have hlt : I.card<(univ : Finset V).card := by
    rw [hcard,Finset.card_univ]
    have hn := path_cover_succ_le_order_of_edge hadj
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let A : Finset V := {z}
  have hA : IndependentOn G A := by
    intro x hx y hy hxy
    have hx' : x=z := mem_singleton.mp hx
    have hy' : y=z := mem_singleton.mp hy
    exact hxy.ne (hx'.trans hy'.symm)
  have hguard : CycleGuardOn G (A∪I) 1 := by
    intro x p hp _
    have hh := hp.three_le_length
    omega
  have hF : AcyclicLiteral (G.induce ((A∪I : Finset V) : Set V)) :=
    small_shore_acyclic A I A hguard (subset_refl A) hA hI (by simp [A])
  have hbound := forest_card_lower G hF
  have he : A∪I=insert z I := by ext x; simp [A]
  rw [he,Finset.card_insert_of_notMem hz,hcard] at hbound
  exact hbound

end FCWOW40EndpointForest
