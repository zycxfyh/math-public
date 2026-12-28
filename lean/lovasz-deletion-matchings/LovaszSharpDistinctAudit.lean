import LovaszSharpWindmillCandidate

open LovaszMin LovaszMin.ThirteenDistinctCandidate LovaszMin.SharpWindmillCandidate

#check LovaszMin.ThirteenDistinctCandidate.at_least_three_minimal_counterexamples
#print LovaszMin.ThirteenDistinctCandidate.NativeWitness
#print LovaszMin.ElevenFinal.CounterexampleAt
#check LovaszMin.ElevenFinal.minimum_counterexample_order
#print axioms LovaszMin.ThirteenDistinctCandidate.at_least_three_minimal_counterexamples
#print axioms LovaszMin.ThirteenDistinctCandidate.peel_forces
#print axioms LovaszMin.ThirteenDistinctCandidate.all_peels_true
#print axioms LovaszMin.ThirteenDistinctCandidate.all_vertices_covered
#print axioms LovaszMin.ThirteenDistinctCandidate.unique_selected
#print axioms LovaszMin.ThirteenDistinctCandidate.all_edges_covered
#print axioms LovaszMin.ThirteenDistinctCandidate.native_witness
#print axioms LovaszMin.ThirteenDistinctCandidate.pairwise_noniso

-- Three different minimum-order graphs, not a complete census.
example : LovaszMin.ThirteenDistinctCandidate.NativeWitness (decode (graphAt 0)) :=
  LovaszMin.ThirteenDistinctCandidate.native_witness 0
example : LovaszMin.ThirteenDistinctCandidate.NativeWitness (decode (graphAt 1)) :=
  LovaszMin.ThirteenDistinctCandidate.native_witness 1
example : LovaszMin.ThirteenDistinctCandidate.NativeWitness (decode (graphAt 2)) :=
  LovaszMin.ThirteenDistinctCandidate.native_witness 2
example : ¬ Nonempty (decode (graphAt 0) ≃g decode (graphAt 1)) :=
  no_iso_original_to_split 1 (by decide)
example : ¬ Nonempty (decode (graphAt 1) ≃g decode (graphAt 2)) :=
  no_iso_A_B

#check LovaszMin.SharpWindmillCandidate.max_five
#check LovaszMin.SharpWindmillCandidate.max_seven
#check LovaszMin.SharpWindmillCandidate.max_nine
#check LovaszMin.SharpWindmillCandidate.max_eleven
#check LovaszMin.SharpWindmillCandidate.f13_at_least_five
#print LovaszMin.SharpWindmillCandidate.HighValues
#print LovaszMin.SharpWindmillCandidate.Conditions
#print axioms LovaszMin.SharpWindmillCandidate.unique_mate
#print axioms LovaszMin.SharpWindmillCandidate.exact_native_witness
#print axioms LovaszMin.SharpWindmillCandidate.max_five
#print axioms LovaszMin.SharpWindmillCandidate.max_seven
#print axioms LovaszMin.SharpWindmillCandidate.max_nine
#print axioms LovaszMin.SharpWindmillCandidate.max_eleven
#print axioms LovaszMin.SharpWindmillCandidate.f13_at_least_five

-- Negative controls: deleted root, wrong edge, nonleaf, incomplete input,
-- false claimed isomorphism invariant, and a nonattainable high count.
theorem bad_deleted_root :
    peelCheck (graphAt 1) ([11] : List (Fin 13)) [(11,7)] = false := by decide +kernel
theorem bad_nonedge :
    peelCheck (graphAt 1) ([11] : List (Fin 13)) [(1,2)] = false := by decide +kernel
theorem bad_nonleaf :
    peelCheck (graphAt 1) ([11] : List (Fin 13)) [(6,7)] = false := by decide +kernel
theorem bad_truncated_cover :
    (List.finRange 13).all
      (fun v => (v == 11) || ([(1,4)] : List (Fin 13 × Fin 13)).any
        (fun e => v == e.1 || v == e.2)) = false := by decide +kernel
theorem bad_triangle_claim :
    triangleCount (graphAt 2) ≠ 2 := by decide +kernel
theorem bad_high_twelve :
    5 ∉ HighValues 11 false := by
  intro h
  have hle := (LovaszMin.SharpWindmillCandidate.max_eleven false).2 h
  have h45 : (5 : Nat) ≤ 4 := hle
  omega
#print axioms bad_deleted_root
#print axioms bad_nonedge
#print axioms bad_nonleaf
#print axioms bad_truncated_cover
#print axioms bad_triangle_claim
#print axioms bad_high_twelve
