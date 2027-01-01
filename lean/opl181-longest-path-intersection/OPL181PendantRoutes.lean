import OPL181PendantEndpoints

namespace OPL181

open PendantExtension

def pendantRouteAt (t : Nat) (i : Fin 6) : List (PendantVertex t) :=
  fullLift t (routeFirst i) (routeLast i) (concreteRouteAt i)

def pendantSixRoutes (t : Nat) : List (List (PendantVertex t)) :=
  (List.finRange 6).map (pendantRouteAt t)

theorem pendant_route_project (t : Nat) (i : Fin 6) :
    project (pendantRouteAt t i)=concreteRouteAt i :=
  fullLift_project t (routeFirst i) (routeLast i) (concreteRouteAt i)

theorem pendant_route_valid (t : Nat) (i : Fin 6) :
    (pendantRouteAt t i).Nodup ∧ (pendantRouteAt t i).IsChain (pendantGraph t).Adj ∧
      (pendantRouteAt t i).length-1=138+2*t := by
  obtain ⟨mid,he⟩ := routeAt_ends i
  have h := concrete_routeAt_valid i
  have hne : concreteRouteAt i≠[] := by
    intro hnil
    have hl := h.2.2
    rw [hnil] at hl
    simp at hl
  refine ⟨fullLift_nodup t _ _ (route_attachments_ne i) _ h.1,?_,?_⟩
  · change (fullLift t (routeFirst i) (routeLast i) (concreteRouteAt i)).IsChain
        (nativeGraph expandedGraph tipEmbedding t).Adj
    rw [he]
    apply fullLift_chain
    rw [←he]
    exact h.2.1
  · change (fullLift t (routeFirst i) (routeLast i) (concreteRouteAt i)).length-1=138+2*t
    rw [fullLift_length t _ _ _ hne,h.2.2]

theorem pendant_route_native (t : Nat) (i : Fin 6) :
    ∃ a b : PendantVertex t, ∃ w : (pendantGraph t).Walk a b,
      w.IsPath ∧ w.support=pendantRouteAt t i ∧ w.length=138+2*t := by
  obtain ⟨mid,he⟩ := routeAt_ends i
  have h := concrete_routeAt_valid i
  have hn : ((tipEmbedding (routeFirst i)::mid)++[tipEmbedding (routeLast i)]).Nodup := by
    rw [←he]
    exact h.1
  have hc : ((tipEmbedding (routeFirst i)::mid)++[tipEmbedding (routeLast i)]).IsChain expandedGraph.Adj := by
    rw [←he]
    exact h.2.1
  obtain ⟨a,b,w,hw,hs,hl⟩ := fullLift_native expandedGraph tipEmbedding t
    (routeFirst i) (routeLast i) (route_attachments_ne i) mid hn hc
  rw [←he] at hs hl
  rw [h.2.2] at hl
  exact ⟨a,b,w,hw,hs,hl⟩

theorem pendant_route_contacts_old (t : Nat) (i : Fin 6) :
    ∃ a : ExpandedVertex, Sum.inl a∈pendantRouteAt t i := by
  obtain ⟨mid,he⟩ := routeAt_ends i
  refine ⟨tipEmbedding (routeFirst i), (project_mem _ _).1 ?_⟩
  rw [pendant_route_project,he]
  exact List.mem_append.mpr (Or.inl List.mem_cons_self)

theorem pendant_six_project (t : Nat) :
    (pendantSixRoutes t).map project=concreteSixRoutes := by
  simp only [pendantSixRoutes,concreteSixRoutes,List.map_map,Function.comp_def,pendant_route_project]

theorem pendant_six_count (t : Nat) : (pendantSixRoutes t).length=6 := by
  simp [pendantSixRoutes]

theorem pendant_six_distinct (t : Nat) : (pendantSixRoutes t).Nodup := by
  apply List.Nodup.of_map project
  rw [pendant_six_project]
  exact concrete_six_distinct

theorem pendant_six_valid (t : Nat) : ∀ p∈pendantSixRoutes t,
    p.Nodup ∧ p.IsChain (pendantGraph t).Adj ∧ p.length-1=138+2*t := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact pendant_route_valid t i

/-- A common new tag would force its old owner into every projection;
    hence the actual old six-list empty intersection stays empty.
    No vertex or path enumeration is performed for symbolic t. -/
theorem pendant_six_empty (t : Nat) :
    ∀ v : PendantVertex t, ∃ p∈pendantSixRoutes t, v∉p := by
  intro v
  by_contra h
  have hall : ∀ p∈pendantSixRoutes t, v∈p := by
    intro p hp
    by_contra hn
    exact h ⟨p,hp,hn⟩
  have hcontact : ∀ p∈pendantSixRoutes t,
      p.IsChain (adj expandedAdj (tagOwner tipEmbedding t) (tagDepth t)) ∧
        ∃ a : ExpandedVertex, Sum.inl a∈p := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(pendant_route_valid t i).2.1,pendant_route_contacts_old t i⟩
  have hs : ∀ a b, expandedAdj a b → expandedAdj b a := by
    intro a b h
    exact (show expandedGraph.Adj a b from h).symm
  obtain ⟨a,ha⟩ := (common_iff_project_common expandedAdj (tagOwner tipEmbedding t)
      (tagDepth t) hs (pendantSixRoutes t) hcontact).mp ⟨v,hall⟩
  obtain ⟨p,hp,hn⟩ := concrete_six_empty a
  have hmem : p∈(pendantSixRoutes t).map project := by
    rw [pendant_six_project]
    exact hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmem
  exact hn (ha q hq)

end OPL181
