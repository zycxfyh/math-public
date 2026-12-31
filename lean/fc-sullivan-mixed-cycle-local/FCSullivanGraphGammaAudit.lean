import FCSullivanGraphGammaBudget
namespace FCSullivanGraph
open Finset

-- One oriented arc 0→1, plus a loop at 2. Original gamma ignores
-- loops and counts every unordered missing pair exactly once.
def gammaFixture : Digraph (Fin 3) :=
  ⟨fun a b => (a=0 ∧ b=1) ∨ (a=2 ∧ b=2)⟩

theorem fixture_missing_zero : nonNeighbors gammaFixture 0 = {2} := by
  ext w
  rw [mem_nonNeighbors]
  change (w≠0 ∧ ¬ (((0 : Fin 3)=0 ∧ w=1) ∨ ((0 : Fin 3)=2 ∧ w=2)) ∧
      ¬ ((w=0 ∧ (0 : Fin 3)=1) ∨ (w=2 ∧ (0 : Fin 3)=2))) ↔ w ∈ ({2} : Finset (Fin 3))
  revert w
  decide +kernel

theorem fixture_missing_one : nonNeighbors gammaFixture 1 = {2} := by
  ext w
  rw [mem_nonNeighbors]
  change (w≠1 ∧ ¬ (((1 : Fin 3)=0 ∧ w=1) ∨ ((1 : Fin 3)=2 ∧ w=2)) ∧
      ¬ ((w=0 ∧ (1 : Fin 3)=1) ∨ (w=2 ∧ (1 : Fin 3)=2))) ↔ w ∈ ({2} : Finset (Fin 3))
  revert w
  decide +kernel

theorem fixture_missing_two : nonNeighbors gammaFixture 2 = {0,1} := by
  ext w
  rw [mem_nonNeighbors]
  change (w≠2 ∧ ¬ (((2 : Fin 3)=0 ∧ w=1) ∨ ((2 : Fin 3)=2 ∧ w=2)) ∧
      ¬ ((w=0 ∧ (2 : Fin 3)=1) ∨ (w=2 ∧ (2 : Fin 3)=2))) ↔ w ∈ ({0,1} : Finset (Fin 3))
  revert w
  decide +kernel

theorem fixture_missing_sum : (∑ v : Fin 3, (nonNeighbors gammaFixture v).card) = 4 := by
  have he (v : Fin 3) : (nonNeighbors gammaFixture v).card =
      if v=2 then 2 else 1 := by
    have hv : v=0 ∨ v=1 ∨ v=2 := by revert v; decide +kernel
    rcases hv with rfl|rfl|rfl
    · rw [fixture_missing_zero]; decide +kernel
    · rw [fixture_missing_one]; decide +kernel
    · rw [fixture_missing_two]; decide +kernel
  rw [Finset.sum_congr rfl (fun v _ => he v)]
  decide +kernel

theorem fixture_gamma : originalNonEdgeCount gammaFixture = 2 := by
  have hh := twice_gamma_eq_missing_sum gammaFixture
  rw [fixture_missing_sum] at hh
  omega

theorem fixture_reverse_arc_not_missing : ¬(gammaFixture.toSimpleGraphInclusiveᶜ).Adj 1 0 := by
  intro h
  have hp := (missing_compl_adj gammaFixture 1 0).mp h
  exact hp.2.2 (Or.inl ⟨rfl,rfl⟩)

#print axioms missing_compl_adj
#print axioms twice_gamma_eq_missing_sum
#print axioms induced_original_free
#print axioms induced_missing_le
#print axioms induced_missing_cap
#print axioms induced_card
#print axioms induced_gamma_le_rooted
#print axioms mem_levelVertices
#print axioms cycle_image_missing_sum
#print axioms level_gamma_budget
#print axioms fixture_missing_zero
#print axioms fixture_missing_one
#print axioms fixture_missing_two
#print axioms fixture_missing_sum
#print axioms fixture_gamma
#print axioms fixture_reverse_arc_not_missing
end FCSullivanGraph
