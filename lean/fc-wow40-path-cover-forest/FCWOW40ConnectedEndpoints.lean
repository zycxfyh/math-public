/- Extra independent endpoint and singleton-forest strengthening. -/
import FCWOW40ConnectedEndpointCore

namespace FCWOW40ConnectedEndpoints
open SimpleGraph Finset FCWOW40Ambient FCWOW40LocalShore FCWOW40BridgeFiber
open FCWOW40PathCoverMerge FCWOW40EndpointForest
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Connected graphs whose minimum cover uses at least two paths
    have an independent set with exactly p+1 vertices. -/
theorem connected_independent_succ (hG : G.Connected)
    (h2 : 2≤pathCoverNumber G) :
    ∃ I : Finset V, IndependentOn G I ∧ I.card=pathCoverNumber G+1 := by
  classical
  obtain ⟨P,hP,hcard⟩ := minimum_cover_exists G
  have hex : ∀ i : P, Nonempty (Piece G i.val) := by
    intro i
    obtain ⟨u,v,q,hq,hs⟩ := hP.2.2 i.val i.property
    exact ⟨⟨u,v,q,hq,hs⟩⟩
  let C : ∀ i : P, Piece G i.val := fun i => Classical.choice (hex i)
  obtain ⟨k,hkn,hka⟩ := connected_cover_has_separate_endpoints hG hP hcard
    (by omega) C
  let a : P→V := fun i => (C i).startV
  let z := (C k).endV
  have hinj : Function.Injective a := by
    intro i j he
    by_contra hn
    have hv : i.val≠j.val := fun h => hn (Subtype.ext h)
    have hd := hP.1 i.val i.property j.val j.property hv
    exact (Finset.disjoint_left.mp hd) (piece_start_mem (C i))
      (by change a i∈j.val; rw [he]; exact piece_start_mem (C j))
  have hsep : ∀ i j : P, i≠j → ¬G.Adj (a i) (a j) := by
    intro i j hn
    exact minimum_piece_endpoints_nonadjacent hP hcard i.property j.property
      (fun he => hn (Subtype.ext he)) (C i) (C j) (Or.inl rfl) (Or.inl rfl)
  let S := (univ : Finset P).image a
  have hS : IndependentOn G S := by
    intro u hu v hv hadj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    by_cases he : i=j
    · subst j
      exact hadj.ne rfl
    · exact hsep i j he hadj
  have hsCard : S.card=pathCoverNumber G := by
    change ((univ : Finset P).image a).card=pathCoverNumber G
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe,hcard]
  have hz : z∉S := by
    intro hz
    obtain ⟨i,_,he⟩ := mem_image.mp hz
    by_cases hi : i=k
    · subst i
      exact hkn he
    · have hv : i.val≠k.val := fun hh => hi (Subtype.ext hh)
      exact (Finset.disjoint_left.mp (hP.1 i.val i.property k.val k.property hv))
        (piece_start_mem (C i)) (by change a i∈k.val; rw [he]; exact piece_end_mem (C k))
  have hza : ∀ i : P, ¬G.Adj z (a i) := by
    intro i
    by_cases he : i=k
    · subst i
      exact fun h => hka h.symm
    · exact minimum_piece_endpoints_nonadjacent hP hcard k.property i.property
        (fun hh => he (Subtype.ext hh.symm)) (C k) (C i) (Or.inr rfl) (Or.inl rfl)
  have hzi : ∀ x∈S, ¬G.Adj z x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hza i
  refine ⟨insert z S,?_,by rw [Finset.card_insert_of_notMem hz,hsCard]⟩
  intro u hu v hv h
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
  · exact h.ne rfl
  · exact hzi _ hv h
  · exact hzi _ hu h.symm
  · exact hS u hu v hv h

/-- One extra point added to an independent set is an induced forest,
    by the already proven singleton-shore k=1 lemma. -/
theorem independent_insert_forest {I : Finset V} (hI : IndependentOn G I)
    (z : V) : AcyclicLiteral (G.induce ((insert z I : Finset V) : Set V)) := by
  let A : Finset V := {z}
  have hA : IndependentOn G A := by
    intro x hx y hy h
    exact h.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  have hg : CycleGuardOn G (A∪I) 1 := by
    intro v p hp _
    have h := hp.three_le_length
    omega
  have h := small_shore_acyclic A I A hg (subset_refl A) hA hI (by simp [A])
  have he : A∪I=insert z I := by ext x; simp [A]
  rw [he] at h
  exact h

theorem connected_pathCover_add_two_le_forest [Nontrivial V]
    (hG : G.Connected) (h2 : 2≤pathCoverNumber G) :
    pathCoverNumber G+2≤forestSize G := by
  obtain ⟨I,hI,hcard⟩ := connected_independent_succ hG h2
  obtain ⟨u,v,hne⟩ := exists_pair_ne V
  obtain ⟨p,_⟩ := hG.exists_isPath u v
  obtain ⟨w,hadj,r,_⟩ := Walk.exists_eq_cons_of_ne hne p
  have hex : ∃ z : V, z∉I := by
    by_cases hu : u∈I
    · by_cases hw : w∈I
      · exact (hI u hu w hw hadj).elim
      · exact ⟨w,hw⟩
    · exact ⟨u,hu⟩
  obtain ⟨z,hz⟩ := hex
  have hf := forest_card_lower G (independent_insert_forest hI z)
  rw [Finset.card_insert_of_notMem hz,hcard] at hf
  omega

end FCWOW40ConnectedEndpoints
