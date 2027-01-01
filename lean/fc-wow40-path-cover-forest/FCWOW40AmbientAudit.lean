import FCWOW40AmbientTerminal
import FCWOW40BridgeGainAudit

namespace FCWOW40AmbientAudit
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40LocalShore FCWOW40BridgeGain FCWOW40Ambient
open FCWOW40BridgeFiberStandaloneAudit
open scoped BigOperators

def full : Finset (Fin 4) := univ

theorem c4_bipartite : BipartiteLiteral (fixtureC4.induce (full : Set (Fin 4))) := by
  apply (bipartite_literal_iff _).mpr
  refine ⟨fun v => ⟨v.val.val % 2,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro u v huv he
  change u.val.val % 2 ≠ v.val.val % 2 at huv
  exact huv (congrArg Fin.val he)

theorem c4_bip_eq : bipSize fixtureC4 = 4 := by
  have hlo := bip_card_lower fixtureC4 c4_bipartite
  have hhi := bip_size_le_univ fixtureC4
  have hc : full.card = 4 := by decide
  rw [hc] at hlo
  have hn : Fintype.card (Fin 4) = 4 := by decide
  rw [hn] at hhi
  omega

theorem c4_max_witness : MaxBipWitness fixtureC4 full :=
  ⟨c4_bipartite,by rw [c4_bip_eq]; decide⟩

def ev : Finset ↥(full : Set (Fin 4)) := univ.filter (fun z => z.val.val % 2 = 0)
def od : Finset ↥(full : Set (Fin 4)) := univ.filter (fun z => z.val.val % 2 = 1)

def oneCellA : Fin 1 → Finset ↥(full : Set (Fin 4)) := fun _ => ev
def oneCellB : Fin 1 → Finset ↥(full : Set (Fin 4)) := fun _ => od

theorem c4_ambient_gain_exact :
    bipSize fixtureC4 + 2 ≤ 2*forestSize fixtureC4 ∧
    (pathCoverNumber fixtureC4+1 ≤ 2 →
      pathCoverNumber fixtureC4+bipSize fixtureC4+1 ≤ 2*forestSize fixtureC4) := by
  let H := fixtureC4.induce (full : Set (Fin 4))
  have hcover : (univ : Finset (Fin 1)).biUnion (fun i => oneCellA i ∪ oneCellB i) =
      (univ : Finset ↥(full : Set (Fin 4))) := by decide
  have hl : ∀ i z, z ∈ oneCellA i ∪ oneCellB i → (0 : Fin 1) = i :=
    fun _ _ _ => Subsingleton.elim _ _
  have hd : ∀ i, Disjoint (oneCellA i) (oneCellB i) := by
    intro i
    change Disjoint ev od
    decide
  have ha : ∀ i, IndependentOn H (oneCellA i) := by
    intro i
    change IndependentOn H ev
    unfold IndependentOn
    decide
  have hb : ∀ i, IndependentOn H (oneCellB i) := by
    intro i
    change IndependentOn H od
    unfold IndependentOn
    decide
  have hs : ∀ i, (oneCellA i).card ≤ (oneCellB i).card := by
    intro i
    change ev.card ≤ od.card
    decide
  have hg : ∀ i, CycleGuardOn H (oneCellA i ∪ oneCellB i) 1 := by
    intro i v q hq _
    have hh := hq.three_le_length
    omega
  have hc : ∀ a b : ↥(full : Set (Fin 4)), s(a,b) ∈ H.edgeSet →
      (0 : Fin 1) ≠ 0 → H.IsBridge s(a,b) := fun _ _ _ hn => (hn rfl).elim
  have h := original_bridge_gain fixtureC4 full c4_max_witness
    (fun _ => (0 : Fin 1)) oneCellA oneCellB (fun _ => 1) hcover hl hd ha hb hs hg hc
  have hsum : (∑ i : Fin 1, gain (oneCellA i).card (oneCellB i).card 1) = 2 := by decide
  rw [hsum] at h
  exact ⟨h.1,h.2.2⟩

/-- The same native cycle rules out a four-vertex induced forest. -/
theorem c4_forest_upper : forestSize fixtureC4 ≤ 3 := by
  unfold forestSize
  apply csSup_le
  · refine ⟨0,∅,?_,by simp⟩
    intro v
    exact (Finset.notMem_empty v.val v.property).elim
  · intro n hn
    obtain ⟨T,hT,rfl⟩ := hn
    have hTcard : T.card ≤ Fintype.card (Fin 4) := T.card_le_univ
    have h4 : Fintype.card (Fin 4) = 4 := by decide
    by_contra hnot
    have he : T.card = 4 := by omega
    have het : T = univ := Finset.eq_univ_of_card T (by rw [h4]; exact he)
    rw [het] at hT
    have hco : ((univ : Finset (Fin 4)) : Set (Fin 4)) = Set.univ := Finset.coe_univ
    rw [hco] at hT
    exact c4_singleton_fibers_not_global.2 hT

theorem c4_forest_eq : forestSize fixtureC4 = 3 := by
  have hl := c4_ambient_gain_exact.1
  have hu := c4_forest_upper
  rw [c4_bip_eq] at hl
  omega

def c4Path : fixtureC4.Walk 0 3 :=
  Walk.cons (show fixtureC4.Adj 0 1 by decide)
    (Walk.cons (show fixtureC4.Adj 1 2 by decide)
      (Walk.cons (show fixtureC4.Adj 2 3 by decide) Walk.nil))

theorem c4_path_cover_le_one : pathCoverNumber fixtureC4 ≤ 1 := by
  let P : Finset (Finset (Fin 4)) := {univ}
  have hP : IsPathCoverLiteral fixtureC4 P := by
    refine ⟨?_,?_,?_⟩
    · intro s1 h1 s2 h2 hne
      have he1 : s1 = univ := Finset.mem_singleton.mp h1
      have he2 : s2 = univ := Finset.mem_singleton.mp h2
      exact (hne (he1.trans he2.symm)).elim
    · decide
    · intro s hs
      have he : s = univ := Finset.mem_singleton.mp hs
      refine ⟨0,3,c4Path,Walk.IsPath.mk' (by decide),?_⟩
      rw [he]
      decide
  unfold pathCoverNumber
  exact Nat.sInf_le ⟨P,by decide,hP⟩

theorem c4_original_nat : pathCoverNumber fixtureC4+bipSize fixtureC4+1 ≤
    2*forestSize fixtureC4 :=
  c4_ambient_gain_exact.2 (by have h := c4_path_cover_le_one; omega)

end FCWOW40AmbientAudit

#print axioms FCWOW40Ambient.bipartite_literal_iff
#print axioms FCWOW40Ambient.maximum_bip_witness_exists
#print axioms FCWOW40Ambient.forest_card_lower
#print axioms FCWOW40Ambient.bip_card_lower
#print axioms FCWOW40Ambient.bip_size_le_univ
#print axioms FCWOW40Ambient.induced_forest_lift
#print axioms FCWOW40Ambient.induced_forest_card_lower
#print axioms FCWOW40Ambient.original_bridge_gain
#print axioms FCWOW40AmbientAudit.c4_bip_eq
#print axioms FCWOW40AmbientAudit.c4_ambient_gain_exact
#print axioms FCWOW40AmbientAudit.c4_forest_eq
#print axioms FCWOW40AmbientAudit.c4_path_cover_le_one
#print axioms FCWOW40AmbientAudit.c4_original_nat
