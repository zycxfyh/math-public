import OPL181ExpandedLiftRoute1
import OPL181ExpandedLiftRoute2
import OPL181ExpandedLiftRoute3
import OPL181ExpandedLiftRoute4
import OPL181ExpandedLiftRoute5
import OPL181ExpandedLiftRoute6
import OPL181Six

namespace OPL181

def concreteRouteAt (i : Fin 6) : List ExpandedVertex :=
  match i.val with
  | 0 => concreteRoute1
  | 1 => concreteRoute2
  | 2 => concreteRoute3
  | 3 => concreteRoute4
  | 4 => concreteRoute5
  | _ => concreteRoute6

def concreteSixRoutes : List (List ExpandedVertex) :=
  (List.finRange 6).map concreteRouteAt

private theorem fin6_cases (i : Fin 6) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
  have h : ∀ i∈List.finRange 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by decide
  exact h i (List.mem_finRange i)

theorem concrete_routeAt_valid (i : Fin 6) :
    (concreteRouteAt i).Nodup ∧ (concreteRouteAt i).IsChain expandedAdj ∧
      (concreteRouteAt i).length-1=138 := by
  rcases fin6_cases i with h|h|h|h|h|h
  · subst i
    have he : concreteRouteAt (0:Fin 6)=concreteRoute1 := rfl
    rw [he]
    exact ⟨concreteRoute1_nodup,concreteRoute1_chain,concreteRoute1_length⟩
  · subst i
    have he : concreteRouteAt (1:Fin 6)=concreteRoute2 := rfl
    rw [he]
    exact ⟨concreteRoute2_nodup,concreteRoute2_chain,concreteRoute2_length⟩
  · subst i
    have he : concreteRouteAt (2:Fin 6)=concreteRoute3 := rfl
    rw [he]
    exact ⟨concreteRoute3_nodup,concreteRoute3_chain,concreteRoute3_length⟩
  · subst i
    have he : concreteRouteAt (3:Fin 6)=concreteRoute4 := rfl
    rw [he]
    exact ⟨concreteRoute4_nodup,concreteRoute4_chain,concreteRoute4_length⟩
  · subst i
    have he : concreteRouteAt (4:Fin 6)=concreteRoute5 := rfl
    rw [he]
    exact ⟨concreteRoute5_nodup,concreteRoute5_chain,concreteRoute5_length⟩
  · subst i
    have he : concreteRouteAt (5:Fin 6)=concreteRoute6 := rfl
    rw [he]
    exact ⟨concreteRoute6_nodup,concreteRoute6_chain,concreteRoute6_length⟩

theorem concrete_routeAt_omits (i : Fin 6) (v : ExpandedVertex) (h : v∈omissionGroup i) :
    v∉concreteRouteAt i := by
  rcases fin6_cases i with hi|hi|hi|hi|hi|hi
  · subst i
    exact concreteRoute1_omits v h
  · subst i
    exact concreteRoute2_omits v h
  · subst i
    exact concreteRoute3_omits v h
  · subst i
    exact concreteRoute4_omits v h
  · subst i
    exact concreteRoute5_omits v h
  · subst i
    exact concreteRoute6_omits v h

theorem concrete_six_valid : ∀ p∈concreteSixRoutes,
    p.Nodup ∧ p.IsChain expandedAdj ∧ p.length-1=138 := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact concrete_routeAt_valid i

/-- For every actual vertex, one of these six concrete expanded simple
    paths misses it. The per-route omission tables were checked separately. -/
theorem concrete_six_empty : ∀ v : ExpandedVertex, ∃ p∈concreteSixRoutes, v∉p := by
  intro v
  refine ⟨concreteRouteAt (omissionIndex v),List.mem_map.mpr
    ⟨omissionIndex v,List.mem_finRange _,rfl⟩,?_⟩
  exact concrete_routeAt_omits (omissionIndex v) v (omission_group_covers v)

theorem concrete_six_count : concreteSixRoutes.length=6 := by
  simp [concreteSixRoutes]

theorem concrete_six_distinct : concreteSixRoutes.Nodup := by decide

theorem concrete_six_projection : concreteSixRoutes.map projectCore=sixRoutes := by
  change [projectCore concreteRoute1,projectCore concreteRoute2,projectCore concreteRoute3,projectCore concreteRoute4,projectCore concreteRoute5,projectCore concreteRoute6]=sixRoutes
  rw [concreteRoute1_projection,concreteRoute2_projection,concreteRoute3_projection,concreteRoute4_projection,concreteRoute5_projection,concreteRoute6_projection] <;> rfl

end OPL181
