/- The apex condition strictly extends even-hole-free graphs (C4) and
   is not automatic even in connected bipartite graphs (K3,3). -/
import FCWOW40ApexEvenHole
import FCWOW40EvenHoleAudit

namespace FCWOW40ApexEvenHoleAudit
open SimpleGraph Finset FCWOW40Ambient FCWOW40EvenHole FCWOW40DefectOne
open FCWOW40ApexEvenHole FCWOW40EvenHoleAudit FCWOW40BridgeFiberStandaloneAudit

theorem c4_apex_even_hole_free : ApexEvenHoleFreeLiteral fixtureC4 := by
  classical
  let S : Set (Fin 4) := ({0} : Set (Fin 4))ᶜ
  letI : Fintype ↥S := Fintype.ofFinite _
  let T : Finset (Fin 4) := univ.erase 0
  have hT : T.card=3 := by decide
  have hsize : Fintype.card ↥S=3 :=
    (Fintype.card_of_finset' (p:=S) T (by intro x; simp [T,S])).trans hT
  refine ⟨0,?_⟩
  change EvenHoleFreeLiteral (fixtureC4.induce S)
  exact even_hole_free_of_card_le_three (show Fintype.card ↥S≤3 by omega)

theorem c4_apex_not_even_hole_free :
    ApexEvenHoleFreeLiteral fixtureC4 ∧ ¬ EvenHoleFreeLiteral fixtureC4 :=
  ⟨c4_apex_even_hole_free,c4_not_even_hole_free⟩

theorem c4_connected : fixtureC4.Connected := by
  have hh : ∀ a b : Fin 4, a=b ∨ fixtureC4.Adj a b ∨
      ∃ z : Fin 4, fixtureC4.Adj a z ∧ fixtureC4.Adj z b := by decide
  refine ⟨?_⟩
  intro a b
  rcases hh a b with h|h|⟨z,hz,hzb⟩
  · subst b
    exact Reachable.rfl
  · exact h.reachable
  · exact hz.reachable.trans hzb.reachable

theorem c4_original_from_apex :
    ⌈(((pathCoverNumber fixtureC4 : ℝ)+(bipSize fixtureC4 : ℝ)+1)/2)⌉≤
      (forestSize fixtureC4 : ℤ) :=
  apex_even_hole_free_original_ceiling c4_connected c4_apex_even_hole_free

def k33 : SimpleGraph (Fin 6) where
  Adj u v := decide (u.val<3) ≠ decide (v.val<3)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
instance : DecidableRel k33.Adj := fun u v =>
  inferInstanceAs (Decidable (decide (u.val<3) ≠ decide (v.val<3)))

/-- For each deleted vertex, choose two remaining vertices in each shore
    and map the parity square onto them. Values alternate left/right. -/
def residualSquare (x : Fin 6) (i : Fin 4) : Fin 6 :=
  if i=0 then (if x=0 then 1 else 0)
  else if i=2 then (if x=2 then 1 else 2)
  else if i=1 then (if x=3 then 4 else 3)
  else (if x=5 then 4 else 5)

theorem residual_square_avoids : ∀ x i, residualSquare x i≠x := by decide
theorem residual_square_injective : ∀ x : Fin 6, ∀ i j : Fin 4,
    residualSquare x i=residualSquare x j → i=j := by decide
theorem residual_square_adjacency : ∀ x : Fin 6, ∀ i j : Fin 4,
    k33.Adj (residualSquare x i) (residualSquare x j) ↔ fixtureC4.Adj i j := by decide

theorem k33_not_apex : ¬ ApexEvenHoleFreeLiteral k33 := by
  intro hA
  obtain ⟨x,hE⟩ := hA
  let e : fixtureC4 ↪g k33.induce ({x}ᶜ : Set (Fin 6)) := {
    toFun := fun i => ⟨residualSquare x i,residual_square_avoids x i⟩
    inj' := fun i j h => residual_square_injective x i j (congrArg Subtype.val h)
    map_rel_iff' := fun {i j} => residual_square_adjacency x i j }
  exact c4_not_even_hole_free (even_hole_free_of_embedding e hE)

theorem k33_connected : k33.Connected := by
  have hh : ∀ a b : Fin 6, a=b ∨ k33.Adj a b ∨
      ∃ z : Fin 6, k33.Adj a z ∧ k33.Adj z b := by decide
  refine ⟨?_⟩
  intro a b
  rcases hh a b with h|h|⟨z,hz,hzb⟩
  · subst b
    exact Reachable.rfl
  · exact h.reachable
  · exact hz.reachable.trans hzb.reachable

theorem literal_apex_consumer {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hA : ∃ x : V, EvenHoleFreeLiteral (G.induce ({x}ᶜ : Set V))) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉≤(forestSize G : ℤ) :=
  apex_even_hole_free_original_ceiling hG hA

example : residualSquare (0:Fin 6) 0=1 := by decide
example : residualSquare (5:Fin 6) 3=4 := by decide

end FCWOW40ApexEvenHoleAudit

#print axioms FCWOW40DefectOne.bipartite_induced_subset
#print axioms FCWOW40DefectOne.bipartite_card_le_three_acyclic
#print axioms FCWOW40DefectOne.three_le_forest_of_three_le_bip
#print axioms FCWOW40DefectOne.two_le_forest_of_edge
#print axioms FCWOW40DefectOne.defect_one_original_nat
#print axioms FCWOW40DefectOne.defect_one_original_ceiling
#print axioms FCWOW40ApexEvenHole.even_hole_free_of_embedding
#print axioms FCWOW40ApexEvenHole.bip_le_forest_add_one_of_apex
#print axioms FCWOW40ApexEvenHole.apex_even_hole_free_original_nat
#print axioms FCWOW40ApexEvenHole.apex_even_hole_free_original_ceiling
#print axioms FCWOW40ApexEvenHoleAudit.c4_apex_not_even_hole_free
#print axioms FCWOW40ApexEvenHoleAudit.c4_original_from_apex
#print axioms FCWOW40ApexEvenHoleAudit.k33_not_apex
#print axioms FCWOW40ApexEvenHoleAudit.k33_connected
#print axioms FCWOW40ApexEvenHoleAudit.literal_apex_consumer
