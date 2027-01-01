import FCWOW40BridgeFiber

namespace FCWOW40BridgeFiberStandaloneAudit
open SimpleGraph FCWOW40BridgeFiber

/-- Minimal genuine four-cycle fixture. No dependency on the uncompiled
original WOW40 forest/counting sources is introduced. -/
def fixtureC4 : SimpleGraph (Fin 4) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel fixtureC4.Adj := fun u v =>
  inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))

def fixtureCycle : fixtureC4.Walk 0 0 :=
  Walk.cons (show fixtureC4.Adj 0 1 by decide)
    (Walk.cons (show fixtureC4.Adj 1 2 by decide)
      (Walk.cons (show fixtureC4.Adj 2 3 by decide)
        (Walk.cons (show fixtureC4.Adj 3 0 by decide) Walk.nil)))

theorem fixtureCycle_isCycle : fixtureCycle.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide,by decide,by decide⟩

theorem fixtureC4_not_acyclic : ¬ AcyclicLiteral fixtureC4 :=
  fun h => h fixtureCycle fixtureCycle_isCycle

theorem c4_singleton_fibers :
    ∀ i : Fin 4,
      AcyclicLiteral (fixtureC4.induce {z | z ∈ (Set.univ : Set (Fin 4)) ∧ z = i}) := by
  intro i
  have same : ∀ a b : {z : Fin 4 // z ∈ (Set.univ : Set (Fin 4)) ∧ z = i}, a = b :=
    fun a b => Subtype.ext (a.property.2.trans b.property.2.symm)
  intro v q hq
  cases q with
  | nil => simp [Walk.isCycle_def, Walk.isTrail_def] at hq
  | cons hab p => exact hab.ne (same _ _)

theorem c4_cross_edge_not_bridge : ¬ fixtureC4.IsBridge s((0 : Fin 4),1) := by
  intro h
  exact h.notMem_edges_of_isCycle fixtureCycle_isCycle (by decide)

theorem c4_singleton_fibers_not_global :
    (∀ i : Fin 4,
      AcyclicLiteral (fixtureC4.induce {z | z ∈ (Set.univ : Set (Fin 4)) ∧ z = i})) ∧
      ¬ AcyclicLiteral (fixtureC4.induce (Set.univ : Set (Fin 4))) := by
  refine ⟨c4_singleton_fibers,?_⟩
  intro h
  let f : fixtureC4 →g fixtureC4.induce (Set.univ : Set (Fin 4)) :=
    ⟨fun z => ⟨z,Set.mem_univ z⟩,fun he => he⟩
  have hf : Function.Injective f := fun a b he => congrArg Subtype.val he
  apply fixtureC4_not_acyclic
  intro v q hq
  exact h (q.map f) (hq.map hf)

/-- Independent import consumer of the exact arbitrary selected-set iff. -/
theorem literal_fiber_iff {V ι : Type*} (G : SimpleGraph V)
    (label : V → ι) (S : Set V)
    (h : ∀ a b, s(a,b) ∈ G.edgeSet →
      label a ≠ label b → G.IsBridge s(a,b)) :
    AcyclicLiteral (G.induce S) ↔
      ∀ i, AcyclicLiteral (G.induce {z | z ∈ S ∧ label z = i}) :=
  FCWOW40BridgeFiber.induced_acyclic_iff_bridge_fibers label S h

example : fixtureCycle.length = 4 := by decide
example : s((0 : Fin 4),1) ∈ fixtureCycle.edges := by decide

end FCWOW40BridgeFiberStandaloneAudit

#print axioms FCWOW40BridgeFiber.support_label_eq
#print axioms FCWOW40BridgeFiber.induced_acyclic_iff_bridge_fibers
#print axioms FCWOW40BridgeFiberStandaloneAudit.fixtureCycle_isCycle
#print axioms FCWOW40BridgeFiberStandaloneAudit.fixtureC4_not_acyclic
#print axioms FCWOW40BridgeFiberStandaloneAudit.c4_singleton_fibers
#print axioms FCWOW40BridgeFiberStandaloneAudit.c4_cross_edge_not_bridge
#print axioms FCWOW40BridgeFiberStandaloneAudit.c4_singleton_fibers_not_global
#print axioms FCWOW40BridgeFiberStandaloneAudit.literal_fiber_iff
