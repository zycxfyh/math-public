/- STATIC audit of exact original IsFree and cycle orientation. -/
import FCSullivanGraphMissing
namespace FCSullivanGraph
open FCSullivanLocal

def controlCycle7 : Digraph (Fin 7) := ⟨fun i j => cyclicNext i = j⟩
theorem cycle7_closed_walk : WalkLen controlCycle7 7 0 0 := by
  have hp := cycle_segment (G := controlCycle7) id (fun _ => rfl) (0 : Fin 7) 6
  have he : forwardDistance (0 : Fin 7) 6 = 6 := by decide +kernel
  rw [he] at hp
  exact walk_snoc hp (by change cyclicNext (6 : Fin 7) = 0; decide +kernel : controlCycle7.Adj 6 0)

theorem literal_cycle7_not_free7 : ¬ OriginalFree controlCycle7 7 := by
  intro hf
  exact (original_free_iff_no_positive_closed_walk controlCycle7 7).mp hf 7
    (by decide) (by decide) 0 cycle7_closed_walk

def controlChord7 : Digraph (Fin 7) :=
  ⟨fun i j => cyclicNext i = j ∨ (i = 0 ∧ j = 2)⟩
theorem chord7_closed_walk6 : WalkLen controlChord7 6 0 0 := by
  have hp := cycle_segment (G := controlChord7) id
    (fun _ => Or.inl rfl) (2 : Fin 7) 0
  have he : forwardDistance (2 : Fin 7) 0 = 5 := by decide +kernel
  rw [he] at hp
  exact walk_cons (Or.inr ⟨rfl,rfl⟩) hp

theorem literal_chord7_not_free6 : ¬ OriginalFree controlChord7 6 := by
  intro hf
  exact (original_free_iff_no_positive_closed_walk controlChord7 6).mp hf 6
    (by decide) (by decide) 0 chord7_closed_walk6

theorem forward_orientation_control : forwardDistance (1 : Fin 7) 0 = 6 := by decide +kernel

#print axioms walk_refl
#print axioms walk_snoc
#print axioms walk_cons
#print axioms walk_reaches
#print axioms positive_walk_reaches
#print axioms transGen_walk
#print axioms original_free_iff_no_positive_closed_walk
#print axioms shortest_closed_exists
#print axioms shortest_length_gt
#print axioms advance_zero
#print axioms advance_step
#print axioms distance_lt_length
#print axioms advance_distance
#print axioms distance_max_successor
#print axioms cycle_segment
#print axioms actual_cycle_orbit
#print axioms shortest_cycle_representation
#print axioms shortest_cycle_chordless
#print axioms actual_mixed_distance
#print axioms original_mixed_card
#print axioms mem_nonNeighbors
#print axioms inner_missing_card_lower
#print axioms inner_missing_subset
#print axioms shortest_cycle_under_missing_cap
#print axioms mem_missingOnCycle
#print axioms outside_not_inner
#print axioms real_missing_sets_disjoint
#print axioms missing_on_cycle_le
#print axioms actual_mixed_missing_lower
#print axioms actual_mixed_unique
#print axioms cycle7_closed_walk
#print axioms literal_cycle7_not_free7
#print axioms chord7_closed_walk6
#print axioms literal_chord7_not_free6
#print axioms forward_orientation_control
end FCSullivanGraph
